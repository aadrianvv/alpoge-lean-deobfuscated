import Notes.InfinitePlaceCancellation.Proof
import Lean

open ArithmeticCore.Roth2.Subspace2
open InfinitePlaceSumFrameTeaching InfinitePlaceStepTeaching InfinitePlaceArithmeticTeaching

set_option smartUnfolding false in
example : (type_of% @coordinateLossSumsToLogHeight) =
    (type_of% @sum_log_place_ratios_eq_log_height) := rfl

set_option smartUnfolding false in
example : (type_of% @infinitePlaceFrameFromMaxCoordinate) =
    (type_of% @unit_sum_local_height_bound) := rfl

/- The original P.M11841 module imports unrelated arithmetic. Below are its
unchanged contracts over the shared Edition predicates. The separate
source-projection comparison checks the original declarations themselves. -/
set_option smartUnfolding false in
example : (type_of% @stepBoundFromAnInfiniteFrame) =
    (∀ {A R : ℕ → ℕ → ℕ → ℕ} {gapDenominator : ℕ → ℕ},
      UniformZeroSumProximityBound A → ExponentialPolynomialZeroBounds R →
        NonTorsionHeightLowerBound gapDenominator → infinitePlaceSumFrameBound →
        nonvanishingTermSelection → selectedTermHeightBounds → exponentialSumErrorEstimate →
        InfinitePlaceExponentialSumBounds (exponentialSumThreshold A R gapDenominator)) := rfl

set_option smartUnfolding false in
example : (type_of% @computableSumBoundsFromFrame) =
    (ComputableZeroSumProximityBound → infinitePlaceSumFrameBound →
      nonvanishingTermSelection → selectedTermHeightBounds → exponentialSumErrorEstimate →
      ComputableInfinitePlaceSumBounds) := rfl

set_option smartUnfolding false in
example : (type_of% @computableInfinitePlaceBoundsFromProximity) =
    (ComputableZeroSumProximityBound → ComputableInfinitePlaceSumBounds) := rfl

open Lean in
set_option maxHeartbeats 24000000 in
run_cmd do
  let root := ``computableInfinitePlaceBoundsFromProximity
  let standard : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let env ← getEnv
  let forbidden := [`ArithmeticCore.Roth2.Subspace2.sum_log_place_ratios_eq_log_height,
    `ArithmeticCore.Roth2.Subspace2.unit_sum_local_height_bound,
    `ArithmeticCore.Roth2.Subspace2.step_bound_of_place_bound,
    `ArithmeticCore.Roth2.Subspace2.step_bound_of_alt_place_bound,
    `ArithmeticCore.Roth2.Subspace2.computable_final_bound_of_place_bound,
    `ArithmeticCore.Roth2.Subspace2.computable_final_bound_of_alt_place,
    `ArithmeticCore.Roth2.Subspace2.simple_data_computable,
    `ArithmeticCore.Roth2.Subspace2.exists_computable_zero_sum_bound]
  let milestones := [``coordinateLossSumsToLogHeight, ``infinitePlaceFrameFromMaxCoordinate,
    `InfinitePlaceStepTeaching.unweightPositiveCancellation, ``stepBoundFromAnInfiniteFrame,
    ``uniform_zero_sum_radical_bound_of_proximity, ``vanishing_power_sum_ratio_height,
    ``recurrenceZerosFromProximity,
    `InfinitePlaceCutoffComputability.computablePrefixMaximum,
    ``InfinitePlaceCutoffComputability.sumThresholdComputable, ``computableSumBoundsFromFrame]
  for name in #[root, ``computableSumBoundsFromFrame, ``stepBoundFromAnInfiniteFrame,
      ``infinitePlaceFrameFromMaxCoordinate, ``coordinateLossSumsToLogHeight] do
    let axioms ← collectAxioms name
    unless axioms.size == standard.length && axioms.all standard.contains do
      throwError "Unexpected axioms in {name}: {axioms}"
  let mut seen : NameSet := {}
  let mut pending : Array Name := #[root]
  while !pending.isEmpty do
    let name := pending.back!
    pending := pending.pop
    unless seen.contains name do
      seen := seen.insert name
      if forbidden.contains name then
        throwError "The teaching proof delegates to {name}"
      let inProject := match env.getModuleIdxFor? name with
        | none => true
        | some idx =>
          let owner := env.header.moduleNames[idx.toNat]!
          (`P.Roth).isPrefixOf owner || (`Notes.InfinitePlaceCancellation).isPrefixOf owner
      if inProject then
        if let some info := env.find? name then
          for dep in info.getUsedConstantsAsSet do
            unless seen.contains dep do pending := pending.push dep
  for milestone in milestones do
    unless seen.any (fun n => n == milestone || privateToUserName? n == some milestone) do
      throwError "Expected the actual proof stage {milestone}"
  logInfo "Checked the single explicit proximity premise and the actual frame, cancellation and cutoff proofs"
