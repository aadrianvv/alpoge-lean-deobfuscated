import SkolemZero.ReadableBoundedDecisionRoute
import P.Roth.S.SkolemReductionAssembly
import Lean

open ArithmeticCore.Roth2.Subspace2

set_option smartUnfolding false in
example :
    (type_of% @SkolemZeroTeaching.decideSkolemZerosFromArithmeticBounds) =
      (type_of% @skolem_decision_reduction) := rfl

open Lean in
set_option maxHeartbeats 3000000 in
run_cmd do
  let adapted := ``SkolemZeroTeaching.decideSkolemZerosFromArithmeticBounds
  let archived := ``skolem_decision_reduction
  let forbidden := [archived, ``recurrence_effective_with_heights,
    ``skolem_bound_existence_reduction, ``recurrence_bound_computable,
    ``skolem_decidable_of_computable_bound]
  let required := [``SkolemZeroTeaching.shiftAfterDroppingZeroLastCoefficient,
    ``SkolemZeroTeaching.computePaddedRecurrenceTerms,
    ``SkolemZeroTeaching.decideSkolemZerosByBoundedSearch,
    ``early_zero_of_modular_periodicity, ``computable_skolem_period_and_bounds]
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  for decl in [adapted, archived] do
    let axs ← collectAxioms decl
    unless axs.all allowed.contains do
      throwError "Unexpected axioms in {decl}: {axs}"
    logInfo m!"Checked {decl}, axioms: {axs}"
  -- Mathlib cannot refer back to either the archived or the teaching assembly.
  let env ← getEnv
  let related (n : Name) : Bool :=
    (env.getModuleIdxFor? n).any fun idx =>
      let owner := env.header.moduleNames[idx.toNat]!
      (`P.Roth).isPrefixOf owner || (`SkolemZero).isPrefixOf owner
  let mut seen : NameSet := {}
  let mut pending : List Name := [adapted]
  while let decl :: rest := pending do
    pending := rest
    unless seen.contains decl do
      seen := seen.insert decl
      if forbidden.contains decl then
        throwError "Teaching route delegates to the original decision assembly or scan: {decl}"
      let info ← getConstInfo decl
      for dep in info.getUsedConstantsAsSet do
        if related dep && !seen.contains dep then
          pending := dep :: pending
  for decl in required do
    unless seen.contains decl do
      throwError "Missing teaching or cutoff ingredient: {decl}"
  logInfo "Exact original type, standard axioms, three teaching milestones, and both cutoff ingredients checked."
