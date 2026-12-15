import P.Hyperbolicity.A.AnalyticPicardFixedPoints
import Notes.AnalyticPicardSelection.Proof
import Lean

namespace AnalyticPicardSelectionReplay

set_option smartUnfolding false in
example : (type_of% @ArithmeticCore.Hyperbolic2.Log2.AnalyticPicardFixedPoints.analyticAt_picard_fixed_point) =
    (type_of% @AnalyticPicardSelectionTeaching.analyticAtSelectedPicardFixedPoint) := rfl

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
  let source := `P.Hyperbolicity.A.AnalyticPicardFixedPoints
  let teaching := `Notes.AnalyticPicardSelection.Proof
  let some sourceIndex := env.getModuleIdx? source | throwError "Missing the original module"
  let some teachingIndex := env.getModuleIdx? teaching | throwError "Missing the teaching module"
  unless sourceIndex.toNat < teachingIndex.toNat do
    throwError "Import the original before the teaching module"
  let old := ``ArithmeticCore.Hyperbolic2.Log2.AnalyticPicardFixedPoints.analyticAt_picard_fixed_point
  let readable := ``AnalyticPicardSelectionTeaching.analyticAtSelectedPicardFixedPoint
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

  let used := b.value.getUsedConstantsAsSet
  unless used.contains ``ArithmeticCore.Hyperbolic2.Log2.PolynomialPicardOperator.analyticAt_picard_operator do
    throwError "The wrapper does not use the established analyticity of the Picard operator"
  let some branch := used.toArray.find? (fun n => privateToUserName? n == some `AnalyticPicardSelectionTeaching.analyticSelectedFixedPoint)
    | throwError "The wrapper does not use the residual/implicit branch argument"
  let some (.thmInfo branchProof) := env.checked.get.find? branch
    | throwError "Missing the implicit branch body"
  let branchInputs := branchProof.value.getUsedConstantsAsSet
  for name in [``norm_fderiv_le_of_lipschitzOn, ``ContDiffAt.contDiffAt_implicitFunction] do
    unless branchInputs.contains name do
      throwError "The branch argument does not use {name}"

  match oldModulePath env sourceIndex [(readable, [])] {} with
  | .error message => throwError "{message}"
  | .ok (some path) => throwError "The teaching proof uses the original proof module: {path}"
  | .ok none => logInfo "Exact Picard selection type; operator, contraction and implicit-branch inputs checked; original proof module isolated."

end
end AnalyticPicardSelectionReplay
