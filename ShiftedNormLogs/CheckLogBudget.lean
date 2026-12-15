import P.AdditionalResults.E.ElementaryLogInequalityForLargeN
import LogBudget
import Lean

open ShiftedNormLogTeaching

set_option smartUnfolding false in
example : (type_of% @logBudgetAtLargeShift) = (type_of% @log_bound_of_large_N) := rfl

open Lean in
run_cmd do
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  for decl in [``logBudgetAtLargeShift, ``log_bound_of_large_N] do
    let axs ← collectAxioms decl
    unless axs.size == allowed.length && axs.all allowed.contains do
      throwError "Unexpected axioms in {decl}: {axs}"
    logInfo m!"Checked {decl}, axioms: {axs}"
  let env ← getEnv
  let some sourceIdx := env.getModuleIdx? `P.AdditionalResults.E.ElementaryLogInequalityForLargeN
    | throwError "Edition source module not loaded"
  let info ← getConstInfo ``logBudgetAtLargeShift
  if info.value? (allowOpaque := true) |>.isNone then
    throwError "Missing teaching proof value"
  for dep in info.getUsedConstantsAsSet do
    if env.getModuleIdxFor? dep == some sourceIdx then
      throwError "Teaching declaration uses its Edition source: {dep}"
