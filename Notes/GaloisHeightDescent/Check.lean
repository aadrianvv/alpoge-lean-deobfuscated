module

import all P.Consequences.G.GaloisDescentHeightBound
import all Notes.NumberFieldHeightExtension.Proof
import all Notes.GaloisHeightDescent.Proof
meta import Lean

namespace GaloisHeightDescentReplay

open Lean
meta section

private def binderModes : Expr → List BinderInfo
  | .forallE _ _ body mode => mode :: binderModes body
  | _ => []

/-- An import preceding both originals cannot depend on either original. -/
private partial def oldModulePath (env : Environment) (firstOld : ModuleIdx) (oldModules : List ModuleIdx)
    (pending : List (Name × List Name)) (seen : NameSet) :
    Except String (Option (List Name)) := do
  match pending with
  | [] => return none
  | (declaration, parents) :: rest =>
    let path := declaration :: parents
    let owner := env.getModuleIdxFor? declaration
    if owner.any (fun idx => oldModules.any (fun early => idx.toNat == early.toNat)) then
      return some path.reverse
    if seen.contains declaration || owner.any (fun idx => decide (idx.toNat < firstOld.toNat)) then
      return ← oldModulePath env firstOld oldModules rest seen
    let some info := env.checked.get.find? declaration
      | throw s!"Missing kernel declaration during proof-use audit: {declaration}"
    if let .axiomInfo _ := info then
      throw s!"Cannot inspect dependency at or after the original module: {declaration}"
    let next := info.getUsedConstantsAsSet.toArray.toList.map (fun dependency => (dependency, path))
    oldModulePath env firstOld oldModules (next ++ rest) (seen.insert declaration)


run_cmd do
  let env := (← getEnv).setExporting false
  let source := `P.Consequences.G.GaloisDescentHeightBound
  let baseSource := `P.Consequences.N.NumberFieldHeightExtensionFormula
  let teaching := `Notes.GaloisHeightDescent.Proof
  let teachingBase := `Notes.NumberFieldHeightExtension.Proof
  let some sourceIndex := env.getModuleIdx? source | throwError "Missing the original descent module"
  let some baseSourceIndex := env.getModuleIdx? baseSource | throwError "Missing the original height module"
  let some teachingIndex := env.getModuleIdx? teaching | throwError "Missing the teaching descent module"
  let some teachingBaseIndex := env.getModuleIdx? teachingBase | throwError "Missing the teaching height module"
  unless baseSourceIndex.toNat < sourceIndex.toNat &&
    sourceIndex.toNat < teachingBaseIndex.toNat && teachingBaseIndex.toNat < teachingIndex.toNat do
    throwError "Expected the original height and descent modules before both teaching modules"

  let cubeHeight := mkPrivateNameCore teaching `GaloisHeightDescentTeaching.logHeightZeroOfCubeFixed
  let minorHeight := mkPrivateNameCore teaching `GaloisHeightDescentTeaching.pairOfMinorHeights
  let factorial := mkPrivateNameCore teaching `GaloisHeightDescentTeaching.logTwiceFactorialLeSquare
  let scalarHeight := mkPrivateNameCore teaching `GaloisHeightDescentTeaching.scalarLogHeightScales
  let pivotMinor := mkPrivateNameCore teaching `GaloisHeightDescentTeaching.existsNonzeroPivotMinor
  let reconstruct := mkPrivateNameCore teaching `GaloisHeightDescentTeaching.reconstructRowFromPivots
  let rowSpan := mkPrivateNameCore teaching `GaloisHeightDescentTeaching.spanOfLeftMatrixProductLe
  let original := ``ArithmeticResults.LogCotangent2.CoefficientHeightReduction.exists_rational_basis_bounded_height
  let adapted := ``GaloisHeightDescentTeaching.existsBaseFieldSpanningFamilyOfBoundedHeight
  let tupleHeight := ``NumberFieldHeightExtensionTeaching.logarithmicHeightScalesInExtension
  unless (env.getModuleIdxFor? tupleHeight).any (fun idx => idx.toNat == teachingBaseIndex.toNat) do
    throwError "Wrong source for the readable tuple-height input"
  let pairs := [
    (mkPrivateNameCore source `ArithmeticResults.LogCotangent2.CoefficientHeightReduction.log_height_eq_zero_of_cube_eq_self, cubeHeight),
    (mkPrivateNameCore source `ArithmeticResults.LogCotangent2.CoefficientHeightReduction.log_height_pair_minors_le, minorHeight),
    (mkPrivateNameCore source `ArithmeticResults.LogCotangent2.CoefficientHeightReduction.log_factorial_mul_two_le_sq, factorial),
    (mkPrivateNameCore source `ArithmeticResults.LogCotangent2.CoefficientHeightReduction.log_height_one_algebra_map, scalarHeight),
    (mkPrivateNameCore source `ArithmeticResults.LogCotangent2.CoefficientHeightReduction.exists_injective_minor_det_ne_zero, pivotMinor),
    (original, adapted)]
  let allowedAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  for (old, readable) in pairs do
    unless (env.getModuleIdxFor? old).any (fun idx => idx.toNat == sourceIndex.toNat) do
      throwError "Wrong source module for {old}"
    unless (env.getModuleIdxFor? readable).any (fun idx => idx.toNat == teachingIndex.toNat) do
      throwError "Wrong teaching module for {readable}"
    let some (.thmInfo a) := env.checked.get.find? old
      | throwError "Missing original proof: {old}"
    let some (.thmInfo b) := env.checked.get.find? readable
      | throwError "Missing teaching proof: {readable}"
    unless a.type.eqv b.type && a.levelParams == b.levelParams &&
        binderModes a.type == binderModes b.type do
      throwError "The original and teaching types differ for {readable}"
  for declaration in (pairs.flatMap fun (old, readable) => [old, readable]) ++ [reconstruct, rowSpan, tupleHeight] do
    let axioms ← collectAxioms declaration
    let unexpected := axioms.filter (fun axiomName => !(allowedAxioms.contains axiomName))
    unless unexpected.isEmpty do
      throwError "Unexpected axioms in {declaration}: {unexpected}"

  let inputs := [(adapted, [minorHeight, factorial, scalarHeight, pivotMinor, reconstruct, rowSpan,
      ``Matrix.mulVec_cramer, ``IsGalois.mem_range_algebraMap_iff_fixed]),
    (minorHeight, [cubeHeight, ``Height.logHeight_linearMap_apply_le, ``Height.logHeight_fun_prod_eq]),
    (reconstruct, [``Submodule.span_induction]), (scalarHeight, [tupleHeight])]
  for (proof, required) in inputs do
    let some (.thmInfo info) := env.checked.get.find? proof
      | throwError "Missing teaching proof body: {proof}"
    let dependencies := info.value.getUsedConstantsAsSet
    for declaration in required do
      unless dependencies.contains declaration do
        throwError "{proof} does not use the intended input {declaration}"
  let roots := (pairs.map fun (_, readable) => (readable, [])) ++
    [(reconstruct, []), (rowSpan, []), (tupleHeight, [])]
  match oldModulePath env baseSourceIndex [baseSourceIndex, sourceIndex] roots {} with
  | .error message => throwError "{message}"
  | .ok (some path) => throwError "The readable proof uses an original proof module: {path}"
  | .ok none => logInfo "Six exact original types; named proof inputs checked; both original proof modules isolated."

end
end GaloisHeightDescentReplay
