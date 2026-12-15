module

import P.Arithmetic.H.HomogeneousIdealEliminationStatements
import all P.Arithmetic.S.SylvesterResultantHomogeneity
import all Notes.SylvesterResultantHomogeneity.Proof
meta import Lean

namespace SylvesterResultantHomogeneityReplay

open Lean
open ArithmeticCore.WeightedCopyFamily.HasJacobianPowerIdentity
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
  let source := `P.Arithmetic.S.SylvesterResultantHomogeneity
  let statements := `P.Arithmetic.H.HomogeneousIdealEliminationStatements
  let teaching := `Notes.SylvesterResultantHomogeneity.Proof
  let some sourceIndex := env.getModuleIdx? source | throwError "Missing the original module"
  let some teachingIndex := env.getModuleIdx? teaching | throwError "Missing the teaching module"
  unless sourceIndex.toNat < teachingIndex.toNat do
    throwError "Import the original before the teaching module"
  unless (env.getModuleIdx? statements).any (fun idx => decide (idx.toNat < sourceIndex.toNat)) do
    throwError "The original specification must precede the original proofs"
  let owns (idx : ModuleIdx) (n : Name) :=
    (env.getModuleIdxFor? n).any (fun owner => owner.toNat == idx.toNat)

  let determinant := ``SylvesterResultantHomogeneityTeaching.determinantHomogeneousFromWeightBalance
  let coeff := ``SylvesterResultantHomogeneityTeaching.homogeneousCoefficientAfterEliminating
  let colWeight := ``SylvesterResultantHomogeneityTeaching.sylvesterColumnWeight
  let originalWeight := ``ResultantHomogeneity.sylvesterColumnDegree
  let balance := ``SylvesterResultantHomogeneityTeaching.sylvesterWeightBalance
  let entry := ``SylvesterResultantHomogeneityTeaching.sylvesterEntryDegree
  let resultant := ``SylvesterResultantHomogeneityTeaching.resultantHomogeneousOfEqualDegree
  let pairs := [
    (``ResultantHomogeneity.det_homogeneous_of_weight_differences, determinant),
    (``ResultantHomogeneity.is_homogeneous_coeff_fin_succ_equiv, coeff),
    (originalWeight, colWeight),
    (``ResultantHomogeneity.sylvester_column_weight_sum, balance),
    (``ResultantHomogeneity.sylvester_entry_degree_of_ne_zero, entry),
    (``resultant_is_homogeneous, resultant)]
  let allowedAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  for (old, readable) in pairs do
    unless owns sourceIndex old && owns teachingIndex readable do
      throwError "Wrong source or teaching module for {old} / {readable}"
    let some a := env.checked.get.find? old
      | throwError "Missing original declaration: {old}"
    let some b := env.checked.get.find? readable
      | throwError "Missing teaching declaration: {readable}"
    -- Two statements refer to the column-weight definition. Compare after
    -- exactly that rename; the defining value is checked below.
    let renamedType := a.type.replace fun e => match e with
      | .const n levels => if n == originalWeight then some (.const colWeight levels) else none
      | _ => none
    unless renamedType.eqv b.type && a.levelParams == b.levelParams &&
        binderModes a.type == binderModes b.type do
      throwError "The original and teaching types differ for {readable}"
    match a, b with
    | .defnInfo a, .defnInfo b =>
      unless readable == colWeight && a.value.eqv b.value do
        throwError "Changed column-weight definition: {readable}"
    | .thmInfo _, .thmInfo _ =>
      if readable == colWeight then throwError "Expected the actual column-weight definition"
    | _, _ => throwError "Different declaration kinds for {old} and {readable}"
    for declaration in [old, readable] do
      let axioms ← collectAxioms declaration
      let unexpected := axioms.filter (fun axiomName => !(allowedAxioms.contains axiomName))
      unless unexpected.isEmpty do
        throwError "Unexpected axioms in {declaration}: {unexpected}"

  let permutationDegree :=
    mkPrivateNameCore teaching `SylvesterResultantHomogeneityTeaching.permutationDegree
  let shiftedCoefficientDegree :=
    mkPrivateNameCore teaching `SylvesterResultantHomogeneityTeaching.shiftedCoefficientDegree
  let inputs := [
    (permutationDegree, [``Equiv.sum_comp, ``Nat.sub_add_cancel]),
    (determinant, [permutationDegree, ``Matrix.det_apply']),
    (balance, [``Fin.sum_univ_add]),
    (shiftedCoefficientDegree, [coeff]),
    (entry, [shiftedCoefficientDegree]),
    (resultant, [determinant, balance, entry])]
  for (proof, required) in inputs do
    unless owns teachingIndex proof do
      throwError "Wrong teaching module for {proof}"
    let some (.thmInfo info) := env.checked.get.find? proof
      | throwError "Missing teaching proof body: {proof}"
    let dependencies := info.value.getUsedConstantsAsSet
    for declaration in required do
      unless dependencies.contains declaration do
        throwError "{proof} does not use the intended input {declaration}"
  let roots := pairs.map fun (_, readable) => (readable, [])
  match oldModulePath env sourceIndex roots {} with
  | .error message => throwError "{message}"
  | .ok (some path) => throwError "The teaching proof uses the original proof module: {path}"
  | .ok none => logInfo "Six exact original types; column-weight definition and proof inputs checked; original proof module isolated."

end
end SylvesterResultantHomogeneityReplay
