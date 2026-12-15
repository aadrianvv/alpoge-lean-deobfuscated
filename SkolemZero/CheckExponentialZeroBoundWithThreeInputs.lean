import P.Roth.R.RecurrenceBoundFromPowerSumEstimates
import P.Roth.I.IntegerEvaluationHeightBound
import P.Roth.S.SingleCoordinateHeightBound
import P.Roth.L.LogarithmicSelfBoundInversion
import SkolemZero.ExponentialZeroBoundWithThreeInputs
import Lean

open ArithmeticCore.Roth2.Subspace2
open SkolemZeroTeaching

/-- Infer the reference type by specializing the original six-input theorem,
rather than writing a new target for the comparison. -/
private theorem archivedThreeInputSpecialization
    {sumBound : ℕ → ℕ → ℕ → ℕ} {gapDenominator : ℕ → ℕ}
    (vanishingSum : VanishingSumRatioHeightBound sumBound)
    (nonTorsionHeight : NonTorsionHeightLowerBound gapDenominator)
    (heightLowerBounds : FormHeightAndSupNormLowerBounds) :
    (type_of% (rec_bound_of_power_sum_estimates vanishingSum nonTorsionHeight
      polynomial_eval_int_height_le form_height_single_le le_of_le_add_mul_log heightLowerBounds)) :=
  rec_bound_of_power_sum_estimates vanishingSum nonTorsionHeight
    polynomial_eval_int_height_le form_height_single_le le_of_le_add_mul_log heightLowerBounds

set_option smartUnfolding false in
example :
    (type_of% @exponentialZerosBoundedWithThreeHeightInputs) =
      (type_of% @archivedThreeInputSpecialization) := rfl

open Lean in
run_cmd do
  let readable := ``exponentialZerosBoundedWithThreeHeightInputs
  let original := ``archivedThreeInputSpecialization
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let originalAxioms ← collectAxioms original
  let readableAxioms ← collectAxioms readable
  unless (originalAxioms.all fun n => allowed.contains n) &&
      (readableAxioms.all fun n => originalAxioms.contains n) &&
      (originalAxioms.all fun n => readableAxioms.contains n) do
    throwError "Axiom mismatch: {originalAxioms}, {readableAxioms}"
  let env ← getEnv
  let some proof := env.find? readable
    | throwError "Missing the three-input teaching theorem"
  let required := [``exponentialZerosBoundedByPowerSumHeights, ``integerPolynomialEvaluationHeight,
    ``coordinateFormHeightLe, ``absorbLogarithmicSelfBound]
  for name in required do
    unless proof.getUsedConstantsAsSet.contains name do
      throwError "Missing a teaching dependency: {name}"
  let forbidden := [``rec_bound_of_power_sum_estimates, ``polynomial_eval_int_height_le,
    ``form_height_single_le, ``le_of_le_add_mul_log]
  let sourceModules := [`P.Roth.R.RecurrenceBoundFromPowerSumEstimates,
    `P.Roth.I.IntegerEvaluationHeightBound, `P.Roth.S.SingleCoordinateHeightBound,
    `P.Roth.L.LogarithmicSelfBoundInversion]
  let mut seen : NameSet := {}
  let mut pending : Array Name := #[readable]
  while !pending.isEmpty do
    let name := pending.back!
    pending := pending.pop
    unless seen.contains name do
      seen := seen.insert name
      let owner := (env.getModuleIdxFor? name).map fun idx => env.header.moduleNames[idx.toNat]!
      if forbidden.contains name || (owner.any sourceModules.contains) then
        throwError "The specialization delegates to a replaced proof: {name}"
      let inProject := owner.all fun origin => (`P.Roth).isPrefixOf origin || (`SkolemZero).isPrefixOf origin
      if inProject then
        if let some info := env.find? name then
          for dep in info.getUsedConstantsAsSet do
            unless seen.contains dep do pending := pending.push dep
  logInfo "Exact three-input specialization matches the archive and calls all four teaching dependencies."
