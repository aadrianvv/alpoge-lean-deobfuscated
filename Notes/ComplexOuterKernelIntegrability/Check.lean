import P.AbelianHeights.C.ComplexIntegralWithThreeSingularities
import Notes.ComplexOuterKernelIntegrability.Proof
import Lean

open ArithmeticCore.AbelianHeights2.ArtinSchreier
open ComplexOuterKernelIntegrability

set_option smartUnfolding false in
example :
    (type_of% @integrableBallPower) = (type_of% @integrable_ball_norm_sub_rpow_neg) := rfl
set_option smartUnfolding false in
example :
    (type_of% @integrableShiftedInverseTail) = (type_of% @integrable_shifted_inverse_tail) := rfl

namespace ComplexOuterKernelIntegrability.Check

open Lean Elab Command

private def auditDependencies (target : Name) (required : List Name) : CommandElabM Unit := do
  let env ← getEnv
  let oldNamespace := `ArithmeticCore.AbelianHeights2.ArtinSchreier
  let mut seen : NameSet := {}
  let mut reached : NameSet := {}
  let mut pending : Array Name := #[target]
  while !pending.isEmpty do
    let declaration := pending.back!
    pending := pending.pop
    unless seen.contains declaration do
      seen := seen.insert declaration
      let visibleName := privateToUserName declaration
      if oldNamespace.isPrefixOf visibleName then
        throwError "Original AbelianHeights declaration used by {target}: {declaration}"
      reached := reached.insert visibleName
      let some info := env.find? declaration
        | throwError "Missing dependency of {target}: {declaration}"
      for dependency in info.getUsedConstantsAsSet do
        unless seen.contains dependency do
          pending := pending.push dependency
  for dependency in required do
    unless reached.contains dependency do
      throwError "Expected {target} to use {dependency}"

set_option maxHeartbeats 6000000 in
run_cmd do
  let env ← getEnv
  let originalModule := `P.AbelianHeights.C.ComplexIntegralWithThreeSingularities
  let teachingModule := `Notes.ComplexOuterKernelIntegrability.Proof
  let some originalIndex := env.getModuleIdx? originalModule
    | throwError "Missing original Edition module {originalModule}"
  let some teachingIndex := env.getModuleIdx? teachingModule
    | throwError "Missing independent teaching module {teachingModule}"
  let pairs : List (Name × Name) := [
    (``integrable_ball_norm_sub_rpow_neg, ``integrableBallPower),
    (``integrable_shifted_inverse_tail, ``integrableShiftedInverseTail)]
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  for (original, teaching) in pairs do
    unless env.getModuleIdxFor? original == some originalIndex &&
        env.getModuleIdxFor? teaching == some teachingIndex do
      throwError "Wrong declaration origin: {original}, {teaching}"
    for name in [original, teaching] do
      unless (← getConstInfo name).isTheorem do
        throwError "Expected a theorem: {name}"
      let used ← collectAxioms name
      let unexpected := used.filter fun axiomName => !(allowed.contains axiomName)
      unless unexpected.isEmpty do
        throwError "Unexpected axioms in {name}: {unexpected}"
  auditDependencies ``integrableBallPower
    [``MeasureTheory.integrableOn_ball_of_norm_le_rpow,
      ``MeasureTheory.measurePreserving_sub_right]
  auditDependencies ``integrableShiftedInverseTail
    [``integrableBallPower, `ComplexOuterKernelIntegrability.inverseProductLeCubicTail,
      ``integrable_one_add_norm]
  logInfo "Checked both complete theorem types, native declaration origins, standard axioms and proof dependencies"

end ComplexOuterKernelIntegrability.Check
