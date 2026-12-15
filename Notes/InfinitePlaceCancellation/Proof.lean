import Notes.InfinitePlaceCancellation.Step
import Notes.InfinitePlaceCancellation.ComputableThreshold
import P.Roth.E.ExplicitKappa40Constant
import P.Roth.Z.ZeroSumLocalFormSelection
import P.Roth.Z.ZeroSumTailHeightComparison
import P.Roth.H.HeightsAfterPrependingOne
import P.Roth.R.RecurrenceBoundFromPowerSumEstimates
import P.Roth.V.VanishingPowerSumRatioHeight
import P.Roth.M.MinimalVanishingSubsum
import P.Roth.S.ScalarHeightsAndFinitePlaceSupport
import P.Roth.N.NondegenerateExpPolyNonvanishing
import P.Roth.E.ExponentialPolynomialHeightEstimates
import P.Roth.L.LogarithmicThresholdInequalities

/-!
# From a computable proximity bound to an infinite-place sum bound

Use the same proximity function in two ways. The existing radical and
ratio estimates turn it into a recurrence zero threshold. Separately,
the infinite-place estimate uses it to bound the actual cancellation of
the surviving terms. Its final threshold takes maxima over all possible
subsum sizes. The witness is certified computable before using it as a
valid estimate.

The deep computable zero-sum proximity bound remains the single input.
A height-gap denominator is not the independent discriminant bound
used later by the positivity argument.
-/

namespace InfinitePlaceArithmeticTeaching

open ArithmeticCore.Roth2.Subspace2
open InfinitePlaceStepTeaching InfinitePlaceCutoffComputability

-- Project 03 · P.M48687 · lines 85–88, 124–128 · retained arithmetic calls
/-- Derive the zero threshold from the same proximity function that will
be used in the infinite-place cancellation step. None of the unit-sum,
tail, or ratio height estimates is reproved here. -/
theorem recurrenceZerosFromProximity {A : ℕ → ℕ → ℕ → ℕ}
    (proximity : UniformZeroSumProximityBound A) :
    ExponentialPolynomialZeroBounds (exponentialZeroBoundConstant (kappa40_2 A) heightGapDenominator) := by
  have radical : UniformZeroSumRadicalBound (kappa40_2 A) :=
    uniform_zero_sum_radical_bound_of_proximity proximity
      zero_sum_frame_proximity_bound zero_sum_tail_height_bounds
      sum_coordinate_forms_discriminant_identity list_height_and_log_bounds
  have ratios : VanishingSumRatioHeightBound (kappa40_2 A) :=
    vanishing_power_sum_ratio_height radical exists_minimal_vanishing_subsum2
      scalar_height_and_support_bounds
  exact rec_bound_of_power_sum_estimates ratios height_gap_of_not_root_of_unity
    polynomial_eval_int_height_le form_height_single_le le_of_le_add_mul_log height_basic_bounds

-- Project 03 · P.M11841 · lines 284–289 · w774009 · adapted
set_option smartUnfolding false in
/-- The original assembly contract. Fix the cutoff first, then prove
separately that its numerical recipe is computable and that it works. -/
theorem computableSumBoundsFromFrame (proximity : ComputableZeroSumProximityBound)
    (frame : infinitePlaceSumFrameBound) (selectTerms : nonvanishingTermSelection)
    (termHeights : selectedTermHeightBounds) (errorBudget : exponentialSumErrorEstimate) :
    ComputableInfinitePlaceSumBounds := by
  obtain ⟨algorithm, computesProximity, validProximity⟩ := proximity
  let A : ℕ → ℕ → ℕ → ℕ := fun n d t => algorithm (n, d, t)
  let Z : ℕ → ℕ → ℕ → ℕ :=
    exponentialZeroBoundConstant (kappa40_2 A) heightGapDenominator
  let cutoff : ℕ × ℕ × ℕ × ℕ → ℕ :=
    fun p => exponentialSumThreshold A Z heightGapDenominator p.1 p.2.1 p.2.2.1 p.2.2.2
  have gapComputable : Computable heightGapDenominator := heightGapDenominatorComputable
  have adjustedComputable : Computable fun p : ℕ × ℕ × ℕ => kappa40_2 A p.1 p.2.1 p.2.2 :=
    (adjustedProximityConstantComputable computesProximity).of_eq fun _ => rfl
  have zerosComputable : Computable fun p : ℕ × ℕ × ℕ => Z p.1 p.2.1 p.2.2 :=
    (recurrenceConstantComputable adjustedComputable gapComputable).of_eq fun _ => rfl
  have cutoffComputable : Computable cutoff :=
    (sumThresholdComputable computesProximity zerosComputable gapComputable).of_eq fun _ => rfl
  have zerosValid : ExponentialPolynomialZeroBounds Z :=
    recurrenceZerosFromProximity validProximity
  have cutoffValid : InfinitePlaceExponentialSumBounds fun n e d t => cutoff (n, e, d, t) :=
    stepBoundFromAnInfiniteFrame (A := A) (R := Z) (gapDenominator := heightGapDenominator)
      validProximity zerosValid height_gap_of_not_root_of_unity frame selectTerms termHeights errorBudget
  exact ⟨cutoff, cutoffComputable, cutoffValid⟩

-- Project 03 · P.M96370 · lines 20–22 · conditional specialization of w547858
/-- The arithmetic input needed by the positivity core follows from a
computable zero-sum proximity bound. That bound is still a hypothesis,
rather than the archived global specialization. -/
theorem computableInfinitePlaceBoundsFromProximity
    (proximity : ComputableZeroSumProximityBound) : ComputableInfinitePlaceSumBounds :=
  computableSumBoundsFromFrame proximity InfinitePlaceSumFrameTeaching.infinitePlaceFrameFromMaxCoordinate
    expPolySum_large_index_nonvanishing exponential_term_height_estimates exponent_height_threshold_ineq

end InfinitePlaceArithmeticTeaching
