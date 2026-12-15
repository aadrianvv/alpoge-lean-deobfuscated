import P.Roth.R.RecurrenceBoundFromPowerSumEstimates
import P.Roth.I.IntegerEvaluationHeightBound
import P.Roth.L.LogarithmicSelfBoundInversion
import SkolemZero.ExponentialZeroBoundWithFourInputs
import Lean

open ArithmeticCore.Roth2.Subspace2
open SkolemZeroTeaching

/-- Infer the reference type by specializing the original six-input theorem,
rather than writing a new target for the comparison. -/
private theorem archivedFourInputSpecialization
    {sumBound : ℕ → ℕ → ℕ → ℕ} {gapDenominator : ℕ → ℕ}
    (vanishingSum : VanishingSumRatioHeightBound sumBound)
    (nonTorsionHeight : NonTorsionHeightLowerBound gapDenominator)
    (coordinateHeight : CoordinateFormHeightBound)
    (heightLowerBounds : FormHeightAndSupNormLowerBounds) :
    (type_of% (rec_bound_of_power_sum_estimates vanishingSum nonTorsionHeight
      polynomial_eval_int_height_le coordinateHeight le_of_le_add_mul_log heightLowerBounds)) :=
  rec_bound_of_power_sum_estimates vanishingSum nonTorsionHeight
    polynomial_eval_int_height_le coordinateHeight le_of_le_add_mul_log heightLowerBounds

set_option smartUnfolding false in
example :
    (type_of% @exponentialZerosBoundedWithFourHeightInputs) =
      (type_of% @archivedFourInputSpecialization) := rfl

open Lean in
run_cmd do
  let readable := ``exponentialZerosBoundedWithFourHeightInputs
  let original := ``archivedFourInputSpecialization
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let originalAxioms ← collectAxioms original
  let readableAxioms ← collectAxioms readable
  unless (originalAxioms.all fun n => allowed.contains n) &&
      (readableAxioms.all fun n => originalAxioms.contains n) &&
      (originalAxioms.all fun n => readableAxioms.contains n) do
    throwError "Axiom mismatch: {originalAxioms}, {readableAxioms}"
  let env ← getEnv
  let some proof := env.find? readable
    | throwError "Missing the four-input teaching theorem"
  let required := [``exponentialZerosBoundedByPowerSumHeights, ``integerPolynomialEvaluationHeight,
    ``absorbLogarithmicSelfBound]
  for name in required do
    unless proof.getUsedConstantsAsSet.contains name do
      throwError "Missing a teaching dependency: {name}"
  let forbidden := [``rec_bound_of_power_sum_estimates, ``polynomial_eval_int_height_le,
    ``le_of_le_add_mul_log]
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
          (`P.Roth).isPrefixOf owner || (`SkolemZero).isPrefixOf owner
      if inProject then
        if let some info := env.find? name then
          for dep in info.getUsedConstantsAsSet do
            unless seen.contains dep do pending := pending.push dep
  logInfo "Exact four-input specialization matches the archive and calls all three teaching proofs."
