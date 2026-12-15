import P.Arithmetic.L.LatticeVolumeDeterminant
import Notes.NonarchimedeanDeterminantRows.Proof
import Lean

namespace NonarchimedeanDeterminantRowsReplay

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
  let source := `P.Arithmetic.L.LatticeVolumeDeterminant
  let teaching := `Notes.NonarchimedeanDeterminantRows.Proof
  let some sourceIndex := env.getModuleIdx? source | throwError "Missing the original module"
  let some teachingIndex := env.getModuleIdx? teaching | throwError "Missing the teaching module"
  unless sourceIndex.toNat < teachingIndex.toNat do
    throwError "Import the original before the teaching module"
  let lower := ``NonarchimedeanDeterminantRowsTeaching.valuationDetLeProductOfRowMaxima
  let upper := ``NonarchimedeanDeterminantRowsTeaching.existsDetOneRowChangeLeValuationDet
  let pairs := [
    (``ArithmeticCore.ValuedFunctionFields.LatticeVolume.valuation_det_le_prod_rowMax, lower),
    (``ArithmeticCore.ValuedFunctionFields.LatticeVolume.exists_sl_reduction_le_det, upper)]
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
    for declaration in [old, readable] do
      let axioms ← collectAxioms declaration
      let unexpected := axioms.filter (fun axiomName => !(allowedAxioms.contains axiomName))
      unless unexpected.isEmpty do
        throwError "Unexpected axioms in {declaration}: {unexpected}"

  for (readable, required) in [(lower, [``Valuation.map_sum_le, ``Finset.le_sup]),
      (upper, [`NonarchimedeanDeterminantRowsTeaching.zeroRowAfterSpecialLinearChange,
        `NonarchimedeanDeterminantRowsTeaching.valuationRowMaxOfDiagonal,
        ``Matrix.nonsing_inv_mul])] do
    let some (.thmInfo info) := env.checked.get.find? readable
      | throwError "Missing teaching body: {readable}"
    let used := info.value.getUsedConstantsAsSet.toArray
    for name in required do
      unless used.any (fun n => (privateToUserName? n).getD n == name) do
        throwError "The teaching proof does not use {name}"
  match oldModulePath env sourceIndex (pairs.map fun (_, readable) => (readable, [])) {} with
  | .error message => throwError "{message}"
  | .ok (some path) => throwError "The teaching proof uses the original proof module: {path}"
  | .ok none => logInfo "Two exact determinant types; actual row-bound and normalization steps checked; original proof module isolated."

end
end NonarchimedeanDeterminantRowsReplay
