module

import all P.Consequences.C.ComplexAutomorphismsAndFiniteOrbits
import all Notes.ComplexAutomorphismOrbits.Proof
meta import Lean

namespace ComplexAutomorphismOrbitsReplay

open Lean
open ArithmeticResults.ThetaRealizationOfModularData.AutomorphismExtension

set_option smartUnfolding false in
example : (type_of% @exists_ringEquiv_extension_complex) =
    (type_of% @ComplexAutomorphismOrbitsTeaching.subfieldAutomorphismExtends) := rfl

set_option smartUnfolding false in
example : (type_of% @extend_algebraic_closure_aut) =
    (type_of% @ComplexAutomorphismOrbitsTeaching.embeddedAlgebraicClosureAutomorphismExtends) := rfl

set_option smartUnfolding false in
example : (type_of% @mem_range_of_finite_aut_orbit) =
    (type_of% @ComplexAutomorphismOrbitsTeaching.finiteOrbitLiesInEmbeddedAlgebraicClosure) := rfl

meta section

private def binderModes : Expr → List BinderInfo
  | .forallE _ _ body mode => mode :: binderModes body
  | _ => []

/-- A module imported before the original cannot depend on the original. -/
private partial def oldModulePath (env : Environment) (source : ModuleIdx)
    (pending : List (Name × List Name)) (seen : NameSet) :
    Except String (Option (List Name)) := do
  match pending with
  | [] => return none
  | (declaration, parents) :: rest =>
    let path := declaration :: parents
    let owner := env.getModuleIdxFor? declaration
    if owner.any (fun idx => idx.toNat == source.toNat) then
      return some path.reverse
    if seen.contains declaration || owner.any (fun idx => decide (idx.toNat < source.toNat)) then
      return ← oldModulePath env source rest seen
    let some info := env.checked.get.find? declaration
      | throw s!"Missing kernel declaration during proof-use audit: {declaration}"
    if let .axiomInfo _ := info then
      throw s!"Cannot inspect dependency at or after the original module: {declaration}"
    let next := info.getUsedConstantsAsSet.toArray.toList.map (fun dependency => (dependency, path))
    oldModulePath env source (next ++ rest) (seen.insert declaration)

run_cmd do
  let env := (← getEnv).setExporting false
  let source := `P.Consequences.C.ComplexAutomorphismsAndFiniteOrbits
  let teaching := `Notes.ComplexAutomorphismOrbits.Proof
  let some sourceIndex := env.getModuleIdx? source | throwError "Missing the original module"
  let some teachingIndex := env.getModuleIdx? teaching | throwError "Missing the teaching module"
  unless sourceIndex.toNat < teachingIndex.toNat do
    throwError "Import the original before the teaching module"
  let owns (idx : ModuleIdx) (name : Name) :=
    (env.getModuleIdxFor? name).any (fun owner => owner.toNat == idx.toNat)

  let subfield := ``ComplexAutomorphismOrbitsTeaching.subfieldAutomorphismExtends
  let embedded := ``ComplexAutomorphismOrbitsTeaching.embeddedAlgebraicClosureAutomorphismExtends
  let finiteOrbit := ``ComplexAutomorphismOrbitsTeaching.finiteOrbitLiesInEmbeddedAlgebraicClosure
  let pairs := [
    (``exists_ringEquiv_extension_complex, subfield),
    (``extend_algebraic_closure_aut, embedded),
    (``mem_range_of_finite_aut_orbit, finiteOrbit)]
  let allowedAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  for (old, readable) in pairs do
    unless owns sourceIndex old && owns teachingIndex readable do
      throwError "Wrong source or teaching module for {old} / {readable}"
    let some (.thmInfo a) := env.checked.get.find? old
      | throwError "Missing original theorem: {old}"
    let some (.thmInfo b) := env.checked.get.find? readable
      | throwError "Missing teaching theorem: {readable}"
    unless a.levelParams == b.levelParams && binderModes a.type == binderModes b.type do
      throwError "The original and teaching universe parameters or binder modes differ for {readable}"
    unless a.type.eqv b.type do
      logInfo "Structural type comparison differs for {readable}; the kernel equality above is authoritative."
    for declaration in [old, readable] do
      let axioms ← collectAxioms declaration
      let unexpected := axioms.filter (fun axiomName => !(allowedAxioms.contains axiomName))
      unless unexpected.isEmpty do
        throwError "Unexpected axioms in {declaration}: {unexpected}"

  let polynomialAction := mkPrivateNameCore teaching `ComplexAutomorphismOrbitsTeaching.extendPolynomialAction
  let algebraic := mkPrivateNameCore teaching `ComplexAutomorphismOrbitsTeaching.extendOverAlgebraicBase
  let translate := mkPrivateNameCore teaching `ComplexAutomorphismOrbitsTeaching.translateVariable
  let transcendental :=
    mkPrivateNameCore teaching `ComplexAutomorphismOrbitsTeaching.transcendentalOutsideEmbeddedClosure
  let inputs := [
    (polynomialAction, [``IsFractionRing.ringEquivOfRingEquiv,
      ``AlgebraicIndependent.aevalEquivField_algebraMap_apply_coe]),
    (subfield, [``exists_isTranscendenceBasis, polynomialAction, algebraic]),
    (embedded, [subfield]),
    (finiteOrbit, [polynomialAction, subfield, translate, transcendental,
      ``Set.infinite_of_injective_forall_mem])]
  for (declaration, required) in inputs do
    unless owns teachingIndex declaration do
      throwError "Wrong teaching module for {declaration}"
    let some (.thmInfo info) := env.checked.get.find? declaration
      | throwError "Missing actual teaching theorem: {declaration}"
    let dependencies := info.value.getUsedConstantsAsSet
    for premise in required do
      unless dependencies.contains premise do
        throwError "{declaration} does not use the intended input {premise}"

  let roots := pairs.map fun (_, readable) => (readable, [])
  match oldModulePath env sourceIndex roots {} with
  | .error message => throwError "{message}"
  | .ok (some path) => throwError "The teaching proof uses the original proof module: {path}"
  | .ok none => logInfo "Three exact original types; common transport and orbit steps checked; original proof module isolated."

end
end ComplexAutomorphismOrbitsReplay
