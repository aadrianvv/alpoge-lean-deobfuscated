import P.GeometricBounds.H.HolomorphicAreaBoundByMultiplicity
import Notes.HolomorphicAreaMultiplicity.Proof
import Lean

namespace HolomorphicAreaMultiplicityReplay

set_option smartUnfolding false in
example : (type_of% @ArithmeticCore.MilnorWood2.PlaneCurveHeights.ComplexBranchEstimates.CurveAreaBound.HolomorphicAreaBound.lintegral_deriv_sq_le_mul_pi) =
    (type_of% @HolomorphicAreaMultiplicityTeaching.holomorphicAreaLeMultiplicityTimesPi) := rfl

open Lean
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
  let source := `P.GeometricBounds.H.HolomorphicAreaBoundByMultiplicity
  let teaching := `Notes.HolomorphicAreaMultiplicity.Proof
  let some sourceIndex := env.getModuleIdx? source | throwError "Missing the original module"
  let some teachingIndex := env.getModuleIdx? teaching | throwError "Missing the teaching module"
  unless sourceIndex.toNat < teachingIndex.toNat do
    throwError "Import the original before the teaching module"
  let old := ``ArithmeticCore.MilnorWood2.PlaneCurveHeights.ComplexBranchEstimates.CurveAreaBound.HolomorphicAreaBound.lintegral_deriv_sq_le_mul_pi
  let readable := ``HolomorphicAreaMultiplicityTeaching.holomorphicAreaLeMultiplicityTimesPi
  unless (env.getModuleIdxFor? old).any (fun idx => idx.toNat == sourceIndex.toNat) do
    throwError "Wrong source module for {old}"
  unless (env.getModuleIdxFor? readable).any (fun idx => idx.toNat == teachingIndex.toNat) do
    throwError "Wrong teaching module for {readable}"
  let some (.thmInfo a) := env.checked.get.find? old
    | throwError "Missing original proof: {old}"
  let some (.thmInfo b) := env.checked.get.find? readable
    | throwError "Missing teaching proof: {readable}"
  unless a.levelParams == b.levelParams && binderModes a.type == binderModes b.type do
    throwError "The original and teaching declaration binders differ for {readable}"
  let allowedAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  for declaration in [old, readable] do
    let axioms ← collectAxioms declaration
    let unexpected := axioms.filter (fun axiomName => !(allowedAxioms.contains axiomName))
    unless unexpected.isEmpty do
      throwError "Unexpected axioms in {declaration}: {unexpected}"

  let used := b.value.getUsedConstantsAsSet.toArray
  for required in [`HolomorphicAreaMultiplicityTeaching.injectivePartition,
      `HolomorphicAreaMultiplicityTeaching.areaOnInjectivePiece, `HolomorphicAreaMultiplicityTeaching.imageMultiplicityBound,
      ``MeasureTheory.lintegral_iUnion, ``MeasureTheory.lintegral_tsum] do
    unless used.any (fun n => (privateToUserName? n).getD n == required) do
      throwError "The area proof does not use {required}"
  let some areaStep := used.find? (fun n =>
      privateToUserName? n == some `HolomorphicAreaMultiplicityTeaching.areaOnInjectivePiece)
    | throwError "Missing the injective-piece argument"
  let some (.thmInfo areaProof) := env.checked.get.find? areaStep
    | throwError "Missing the injective-piece proof body"
  unless areaProof.value.getUsedConstantsAsSet.contains ``MeasureTheory.lintegral_abs_det_fderiv_eq_addHaar_image do
    throwError "The injective-piece proof does not use Jacobian change of variables"

  match oldModulePath env sourceIndex [(readable, [])] {} with
  | .error message => throwError "{message}"
  | .ok (some path) => throwError "The teaching proof uses the original proof module: {path}"
  | .ok none => logInfo "Exact original area type; partition, Jacobian and fibre count used; original proof module isolated."

end
end HolomorphicAreaMultiplicityReplay
