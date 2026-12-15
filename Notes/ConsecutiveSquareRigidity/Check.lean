module

import P.Consequences.M.MonicSeparabilityAndDiscriminant
import all P.Consequences.P.PowerfulValuesAndSquareRigidity
import all Notes.ConsecutiveSquareRigidity.Proof
meta import Lean

namespace ConsecutiveSquareRigidityReplay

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
  let source := `P.Consequences.P.PowerfulValuesAndSquareRigidity
  let retained := `P.Consequences.M.MonicSeparabilityAndDiscriminant
  let teaching := `Notes.ConsecutiveSquareRigidity.Proof
  let some sourceIndex := env.getModuleIdx? source | throwError "Missing the original module"
  let some teachingIndex := env.getModuleIdx? teaching | throwError "Missing the teaching module"
  unless sourceIndex.toNat < teachingIndex.toNat do
    throwError "Import the original before the teaching module"
  unless (env.getModuleIdx? retained).any (fun idx => decide (idx.toNat < sourceIndex.toNat)) do
    throwError "The retained monic-separability result must not depend on the replaced module"

  let square := mkPrivateNameCore teaching `ConsecutiveSquareRigidityTeaching.powerfulSquare
  let interpolation := mkPrivateNameCore teaching `ConsecutiveSquareRigidityTeaching.squaresFollowQuadratic
  let monicBound := mkPrivateNameCore teaching `ConsecutiveSquareRigidityTeaching.monicPowerfulBoundOfPrimitive
  let rigidity := mkPrivateNameCore teaching `ConsecutiveSquareRigidityTeaching.squareRigidityFromPowerfulBound
  let original := ``ArithmeticResults.HomogeneousMap.derive_powerful_and_square_bounds
  let adapted := ``ConsecutiveSquareRigidityTeaching.derivePowerfulAndSquareBounds
  let statementAlias := ``ArithmeticResults.HomogeneousMap.PowerfulAndSquareSequenceReduction
  let separability := ``ArithmeticResults.monic_separable_iff_discr_ne_zero
  let pairs := [
    (mkPrivateNameCore source `ArithmeticResults.HomogeneousMap.is_powerful_sq, square),
    (mkPrivateNameCore source `ArithmeticResults.HomogeneousMap.squares_eq_quadratic_of_second_diff, interpolation),
    (mkPrivateNameCore source `ArithmeticResults.HomogeneousMap.monic_powerful_bound_of_primitive, monicBound),
    (mkPrivateNameCore source `ArithmeticResults.HomogeneousMap.square_rigidity_of_powerful_bound, rigidity),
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
    if readable == adapted then
      unless b.type.isConstOf statementAlias do throwError "The original conditional statement alias was replaced"
    for declaration in [old, readable] do
      let axioms ← collectAxioms declaration
      let unexpected := axioms.filter (fun axiomName => !(allowedAxioms.contains axiomName))
      unless unexpected.isEmpty do
        throwError "Unexpected axioms in {declaration}: {unexpected}"
      logInfo m!"Exact type and standard axioms: {declaration}"

  let inputs := [(adapted, [monicBound, rigidity]), (monicBound, [separability]),
    (rigidity, [interpolation, square, separability])]
  for (proof, required) in inputs do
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
  | .ok none => logInfo "Five exact original types; named proof inputs checked; original proof module isolated."

end
end ConsecutiveSquareRigidityReplay
