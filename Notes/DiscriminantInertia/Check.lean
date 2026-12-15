module

import Mathlib.NumberTheory.NumberField.Discriminant.Different
import P.Consequences.S.SerreUniformityReductionStatements
import P.Consequences.I.InertiaAndRamificationIndex
import P.Consequences.E.EmbeddingRealizingPrescribedPrime
import P.Consequences.R.RelativeRamificationUnderEmbedding
import P.Consequences.P.PositiveAbsoluteRamificationIndex
import all P.Consequences.D.DiscriminantPrimeRamification
import all P.Consequences.D.DiscriminantInertiaMovesEmbedding
import all Notes.DiscriminantInertia.Proof
meta import Lean

namespace DiscriminantInertiaReplay

open Lean
open ArithmeticResults.DegreeTheory

set_option smartUnfolding false in
example : (type_of% @exists_ramified_prime_of_dvd_discr) =
    (type_of% @DiscriminantInertiaTeaching.discriminantDivisorHasRamifiedPrime) := rfl

set_option smartUnfolding false in
example : (type_of% @exists_inertia_moving_embedding) =
    (type_of% @DiscriminantInertiaTeaching.inertiaMovesEmbeddingAtDiscriminantDivisor) := rfl

meta section

private def binderModes : Expr → List BinderInfo
  | .forallE _ _ body mode => mode :: binderModes body
  | _ => []

/-- A module imported before the original cannot depend on the original. -/
private partial def oldModulePath (env : Environment) (first second : ModuleIdx)
    (pending : List (Name × List Name)) (seen : NameSet) :
    Except String (Option (List Name)) := do
  match pending with
  | [] => return none
  | (declaration, parents) :: rest =>
    let path := declaration :: parents
    let owner := env.getModuleIdxFor? declaration
    if owner.any (fun idx => idx.toNat == first.toNat || idx.toNat == second.toNat) then
      return some path.reverse
    if seen.contains declaration || owner.any (fun idx => decide (idx.toNat < first.toNat)) then
      return ← oldModulePath env first second rest seen
    let some info := env.checked.get.find? declaration
      | throw s!"Missing kernel declaration during proof-use audit: {declaration}"
    if let .axiomInfo _ := info then
      throw s!"Cannot inspect dependency at or after the original module: {declaration}"
    let next := info.getUsedConstantsAsSet.toArray.toList.map (fun dependency => (dependency, path))
    oldModulePath env first second (next ++ rest) (seen.insert declaration)

run_cmd do
  let env := (← getEnv).setExporting false
  let primeSource := `P.Consequences.D.DiscriminantPrimeRamification
  let inertiaSource := `P.Consequences.D.DiscriminantInertiaMovesEmbedding
  let teaching := `Notes.DiscriminantInertia.Proof
  let some primeIndex := env.getModuleIdx? primeSource | throwError "Missing the original prime step"
  let some inertiaIndex := env.getModuleIdx? inertiaSource | throwError "Missing the original inertia step"
  let some teachingIndex := env.getModuleIdx? teaching | throwError "Missing the teaching module"
  unless primeIndex.toNat < inertiaIndex.toNat && inertiaIndex.toNat < teachingIndex.toNat do
    throwError "Load the two original proof modules, in order, before teaching"
  let owns (idx : ModuleIdx) (name : Name) :=
    (env.getModuleIdxFor? name).any (fun owner => owner.toNat == idx.toNat)

  let retained := [
    (``ramifiedInertiaWitness, `P.Consequences.S.SerreUniformityReductionStatements),
    (``exists_embedding_realizing_prime, `P.Consequences.E.EmbeddingRealizingPrescribedPrime),
    (``relative_ramification_order_map, `P.Consequences.R.RelativeRamificationUnderEmbedding),
    (``relative_ramification_index_pos, `P.Consequences.P.PositiveAbsoluteRamificationIndex),
    (``ArithmeticResults.inertia_of_ramification_nondivisibility, `P.Consequences.I.InertiaAndRamificationIndex)]
  for (declaration, moduleName) in retained do
    let some owner := env.getModuleIdx? moduleName | throwError "Missing retained input module {moduleName}"
    unless owner.toNat < primeIndex.toNat && owns owner declaration do
      throwError "Wrong source or import order for retained input {declaration}"

  let primeStep := ``DiscriminantInertiaTeaching.discriminantDivisorHasRamifiedPrime
  let inertiaStep := ``DiscriminantInertiaTeaching.inertiaMovesEmbeddingAtDiscriminantDivisor
  let pairs := [(primeIndex, ``exists_ramified_prime_of_dvd_discr, primeStep),
    (inertiaIndex, ``exists_inertia_moving_embedding, inertiaStep)]
  let allowedAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  for (sourceIndex, old, readable) in pairs do
    unless owns sourceIndex old && owns teachingIndex readable do
      throwError "Wrong source or teaching module for {old} / {readable}"
    let some (.thmInfo a) := env.checked.get.find? old
      | throwError "Missing original theorem: {old}"
    let some (.thmInfo b) := env.checked.get.find? readable
      | throwError "Missing teaching theorem: {readable}"
    unless a.levelParams == b.levelParams && binderModes a.type == binderModes b.type do
      throwError "The original and teaching universes or binder modes differ for {readable}"
    unless a.type.eqv b.type do
      logInfo "Structural type comparison differs for {readable}; the kernel equality above is authoritative."
    for declaration in [old, readable] do
      let axioms ← collectAxioms declaration
      let unexpected := axioms.filter (fun axiomName => !(allowedAxioms.contains axiomName))
      unless unexpected.isEmpty do
        throwError "Unexpected axioms in {declaration}: {unexpected}"

  let cancellation :=
    mkPrivateNameCore teaching `DiscriminantInertiaTeaching.notDvdOrderOfUniformizer
  let inputs := [
    (primeStep, [``NumberField.not_dvd_discr_iff_forall_mem, ``Ideal.ramificationIdx_tower]),
    (cancellation, [``mul_left_cancel₀, ``Int.eq_one_of_mul_eq_one_right]),
    (inertiaStep, [primeStep, ``exists_embedding_realizing_prime, ``relative_ramification_order_map,
      ``relative_ramification_index_pos, cancellation, ``ArithmeticResults.inertia_of_ramification_nondivisibility])]
  for (proof, required) in inputs do
    unless owns teachingIndex proof do
      throwError "Wrong teaching module for {proof}"
    let some (.thmInfo info) := env.checked.get.find? proof
      | throwError "Missing teaching proof body: {proof}"
    let dependencies := info.value.getUsedConstantsAsSet
    for premise in required do
      unless dependencies.contains premise do
        throwError "{proof} does not use the intended input {premise}"

  match oldModulePath env primeIndex inertiaIndex [(primeStep, []), (inertiaStep, [])] {} with
  | .error message => throwError "{message}"
  | .ok (some path) => throwError "The teaching proof uses an original proof module: {path}"
  | .ok none => logInfo "Two exact original types; retained premises and cancellation checked; both original proof modules isolated."

end
end DiscriminantInertiaReplay
