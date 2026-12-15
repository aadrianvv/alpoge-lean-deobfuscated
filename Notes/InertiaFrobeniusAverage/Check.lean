module

import all P.Zeta.F.FrobeniusPairsAndHeckeCharacterAverages
import all Notes.InertiaFrobeniusAverage.Proof
meta import Lean

namespace InertiaFrobeniusAverageReplay

open Lean
open ZetaTheory.LocalFactors
open InertiaFrobeniusAverageTeaching

meta section

private def binderModes : Expr → List BinderInfo
  | .forallE _ _ body mode => mode :: binderModes body
  | _ => []

/-- Collect proof inputs while rejecting any dependence on the original proof module. -/
private partial def proofInputs (env : Environment) (source : ModuleIdx)
    (pending : List (Name × List Name)) (seen : NameSet) : Except String NameSet := do
  match pending with
  | [] => return seen
  | (declaration, parents) :: rest =>
    let path := declaration :: parents
    let owner := env.getModuleIdxFor? declaration
    if owner.any (fun idx => idx.toNat == source.toNat) then
      throw s!"The teaching proof uses the original module: {path.reverse}"
    if seen.contains declaration then
      return ← proofInputs env source rest seen
    let visited := seen.insert declaration
    -- Earlier modules cannot have imported the original.
    if owner.any (fun idx => decide (idx.toNat < source.toNat)) then
      return ← proofInputs env source rest visited
    let some info := env.checked.get.find? declaration
      | throw s!"Missing kernel declaration during proof audit: {declaration}"
    if let .axiomInfo _ := info then
      throw s!"Cannot inspect dependency at or after the original module: {declaration}"
    let next := info.getUsedConstantsAsSet.toArray.toList.map (fun dependency => (dependency, path))
    proofInputs env source (next ++ rest) visited

run_cmd do
  let env := (← getEnv).setExporting false
  let original := `P.Zeta.F.FrobeniusPairsAndHeckeCharacterAverages
  let teaching := `Notes.InertiaFrobeniusAverage.Proof
  let some sourceIndex := env.getModuleIdx? original | throwError "Missing the original module"
  let some teachingIndex := env.getModuleIdx? teaching | throwError "Missing the teaching module"
  unless sourceIndex.toNat < teachingIndex.toNat do
    throwError "Import the original before the teaching module"
  let declarations := [(``FrobeniusAverages.pow_smul_sub_pow_mem_of_is_arith_frob_at, ``frobeniusPowerOnResidue),
    (``FrobeniusAverages.arith_frob_pow_mem_frob_pairs, ``frobeniusPowerIsPair),
    (``FrobeniusAverages.galois_conj_frob_pairs, ``sameResidueActionGivesInertia),
    (``FrobeniusAverages.frobenius_pair_mem_properties, ``inertiaTranslationPreservesPair),
    (``average_frob_eq_hecke_char_pow, ``averageFrobeniusEqualsHeckePower)]
  let allowedAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  for (old, readable) in declarations do
    unless (env.getModuleIdxFor? old).any (fun idx => idx.toNat == sourceIndex.toNat) do
      throwError "Wrong source module for {old}"
    unless (env.getModuleIdxFor? readable).any (fun idx => idx.toNat == teachingIndex.toNat) do
      throwError "Wrong teaching module for {readable}"
    let some (.thmInfo a) := env.checked.get.find? old
      | throwError "Missing original theorem: {old}"
    let some (.thmInfo b) := env.checked.get.find? readable
      | throwError "Missing teaching theorem: {readable}"
    unless a.levelParams == b.levelParams && binderModes a.type == binderModes b.type do
      throwError "The original and teaching declaration binders differ for {readable}"
    match Lean.Kernel.isDefEq env {} a.type b.type with
    | .ok true => pure ()
    | _ => throwError "Kernel type mismatch for {readable}: {a.type} versus {b.type}"
    for declaration in [old, readable] do
      let extra := (← collectAxioms declaration).filter (fun n => !(allowedAxioms.contains n))
      unless extra.isEmpty do throwError "Unexpected axioms in {declaration}: {extra}"

  let some (.thmInfo result) := env.checked.get.find? ``averageFrobeniusEqualsHeckePower
    | throwError "Missing the average proof"
  let direct := result.value.getUsedConstantsAsSet.toArray
  unless direct.any (fun n =>
      (privateToUserName? n).getD n == `InertiaFrobeniusAverageTeaching.fibreSumMatchesHeckePower) do
    throwError "The average proof does not sum the checked prime fibres"
  let roots := declarations.map (fun (_, readable) => (readable, []))
  let inputs ← match proofInputs env sourceIndex roots {} with
    | .error msg => throwError "{msg}"
    | .ok inputs => pure inputs
  let normalizedInputs := inputs.toArray.map (fun n => (privateToUserName? n).getD n)
  for step in [`InertiaFrobeniusAverageTeaching.inertiaEquivPrimeFibre,
      `InertiaFrobeniusAverageTeaching.nontrivialCharacterSumZero,
      ``Equiv.sum_comp, ``Fintype.sum_equiv,
      ``Finset.sum_fiberwise_of_maps_to, ``IsArithFrobAt.exists_of_isInvariant] do
    unless normalizedInputs.contains step do throwError "The checked proofs do not use {step}"
  logInfo "Five exact original types; actual inertia coset and cancellation inputs; no old proof module."

end

end InertiaFrobeniusAverageReplay
