import P.Roth.R.RecurrenceBoundFromPowerSumEstimates
import P.Roth.E.ExplicitHeightGapForNontorsionElements
import P.Roth.I.IntegerEvaluationHeightBound
import P.Roth.S.SingleCoordinateHeightBound
import P.Roth.L.LogarithmicSelfBoundInversion
import P.Roth.B.BasicHeightLowerBounds
import Integration.ExponentialZeroArithmetic.Proof
import Lean

open ArithmeticCore.Roth2.Subspace2
open SkolemZeroTeaching

/-- Infer the reference type from the same five archived arguments.
Only the vanishing-sum ratio estimate remains abstract. -/
private theorem archivedRatioOnlySpecialization
    {sumBound : ℕ → ℕ → ℕ → ℕ}
    (vanishingRatios : VanishingSumRatioHeightBound sumBound) :
    (type_of% (rec_bound_of_power_sum_estimates vanishingRatios height_gap_of_not_root_of_unity
      polynomial_eval_int_height_le form_height_single_le le_of_le_add_mul_log height_basic_bounds)) :=
  rec_bound_of_power_sum_estimates vanishingRatios height_gap_of_not_root_of_unity
    polynomial_eval_int_height_le form_height_single_le le_of_le_add_mul_log height_basic_bounds

example : NontorsionHeightGapTeaching.nonTorsionHeightGapDenominator = heightGapDenominator := rfl

set_option smartUnfolding false in
example :
    (type_of% @exponentialZerosBoundedFromVanishingSumRatios) =
      (type_of% @archivedRatioOnlySpecialization) := rfl

open Lean in
set_option maxHeartbeats 24000000 in
run_cmd do
  let readable := ``exponentialZerosBoundedFromVanishingSumRatios
  let archived := ``archivedRatioOnlySpecialization
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let originalAxioms ← collectAxioms archived
  let readableAxioms ← collectAxioms readable
  unless (originalAxioms.all allowed.contains) &&
      (readableAxioms.all originalAxioms.contains) && (originalAxioms.all readableAxioms.contains) do
    throwError "Axiom mismatch: {originalAxioms}, {readableAxioms}"
  let env ← getEnv
  let some proof := env.find? readable
    | throwError "Missing the ratio-only exponent bound"
  let immediate := [``exponentialZerosBoundedWithThreeHeightInputs,
    ``NontorsionHeightGapTeaching.heightGapOfNotRootOfUnity, ``ExponentialZeroArithmeticTeaching.basicHeightBounds]
  for expected in immediate do
    unless proof.getUsedConstantsAsSet.contains expected do
      throwError "The specialization does not apply {expected}"
  let forbidden := [``rec_bound_of_power_sum_estimates, ``height_gap_of_not_root_of_unity,
    ``polynomial_eval_int_height_le, ``form_height_single_le, ``le_of_le_add_mul_log, ``height_basic_bounds]
  let mut seen : NameSet := {}
  let mut pending : Array Name := #[readable]
  while !pending.isEmpty do
    let name := pending.back!
    pending := pending.pop
    unless seen.contains name do
      seen := seen.insert name
      if forbidden.contains name then
        throwError "The specialization delegates to a replaced proof: {name}"
      let inProject := match env.getModuleIdxFor? name with
        | none => true
        | some idx =>
          let owner := env.header.moduleNames[idx.toNat]!
          (`P.Roth).isPrefixOf owner || (`SkolemZero).isPrefixOf owner || (`Notes).isPrefixOf owner ||
            (`Integration.ExponentialZeroArithmetic).isPrefixOf owner
      if inProject then
        if let some info := env.find? name then
          for dep in info.getUsedConstantsAsSet do
            unless seen.contains dep do pending := pending.push dep
  for expected in [``exponentialZerosBoundedByPowerSumHeights, ``integerPolynomialEvaluationHeight,
      ``coordinateFormHeightLe, ``absorbLogarithmicSelfBound] do
    unless seen.contains expected do
      throwError "Missing the exponent argument or one of its rebuilt estimates: {expected}"
  logInfo m!"Exact ratio-only specialization matches the archive with axioms {readableAxioms}"
