import P.Arithmetic.N.NumberFieldPowerValuationReduction
import DiscretePowerGap
import Lean

open FourTermValuationTeaching
open ArithmeticCore.DiophantineExamples.Field.number_field_power_bound_reduction

set_option smartUnfolding false in
example : (type_of% @powerGapAndOrderEight) =
    (type_of% @discrete_power_gap_and_exp_neg_eight) := rfl

open Lean in
run_cmd do
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  for decl in [``powerGapAndOrderEight, ``discrete_power_gap_and_exp_neg_eight] do
    let axs ← collectAxioms decl
    unless axs.size == allowed.length && axs.all allowed.contains do
      throwError "Unexpected axioms in {decl}: {axs}"
    logInfo m!"Checked {decl}, axioms: {axs}"
  -- The standalone theorem has no local helper declarations.
  let env ← getEnv
  let some sourceIdx := env.getModuleIdx? `P.Arithmetic.N.NumberFieldPowerValuationReduction
    | throwError "Edition source module not loaded"
  let info ← getConstInfo ``powerGapAndOrderEight
  if info.value? (allowOpaque := true) |>.isNone then
    throwError "Missing teaching proof value"
  for dep in info.getUsedConstantsAsSet do
    if env.getModuleIdxFor? dep == some sourceIdx then
      throwError "Teaching proof uses its Edition source: {dep}"
