import P.Roth.B.BasicHeightLowerBounds
import P.Roth.C.CoordinateSumFormHeightFormula
import Notes.InfinitePlaceCancellation.Frame

/-!
# Use an infinite-place frame to bound a sum

Above the nonvanishing threshold, keep the nonzero terms. Their largest
local norm and the norm of their sum differ by a logarithmic loss.
For a positive loss, the readable frame gives a lower bound for
proximity and the zero-sum subspace estimate gives an upper bound
for the same frame. Subtraction leaves just the loss. Restore the
evaluated coefficient and exponentiate to finish.

Only the infinite-place passage is rebuilt. The proximity, vanishing,
nontorsion, term-selection, height and numerical-error estimates remain
inputs with their original types.
-/

namespace InfinitePlaceStepTeaching
open ArithmeticCore.Roth2.Subspace2 NumberField

private theorem multiplyThresholdOfSmallerBound {lower upper : ℕ} {height index : ℝ}
    (ordered : lower ≤ upper) (heightNonnegative : 0 ≤ height)
    (large : (upper : ℝ) * height ≤ index) : (lower : ℝ) * height ≤ index :=
  (mul_le_mul_of_nonneg_right (by exact_mod_cast ordered) heightNonnegative).trans large

/-- Cancel the plain coordinate height from both frame bounds, clear the
field-degree denominator, then discard the infinite-place multiplicity.
The last step uses that the local cancellation loss is nonnegative. -/
private theorem unweightPositiveCancellation
    {degree multiplicity height finiteLog cancellation precision : ℝ} {selectedCount : ℕ}
    (degreePositive : 0 < degree) (precisionNonzero : precision ≠ 0)
    (oneLeMultiplicity : 1 ≤ multiplicity) (cancellationNonnegative : 0 ≤ cancellation)
    (sameFrame :
      (selectedCount : ℝ) * height + multiplicity / degree * cancellation ≤
        ((selectedCount : ℝ) + 1 / precision) * height +
          (selectedCount.choose 2 : ℝ) * (finiteLog / degree)) :
    cancellation ≤ degree * height / precision + (selectedCount.choose 2 : ℝ) * finiteLog := by
  have splitHeight :
      ((selectedCount : ℝ) + 1 / precision) * height =
        (selectedCount : ℝ) * height + height / precision := by ring
  have normalizedLoss : multiplicity / degree * cancellation ≤
      height / precision + (selectedCount.choose 2 : ℝ) * (finiteLog / degree) := by
    linarith only [sameFrame, splitHeight]
  calc
    cancellation ≤ multiplicity * cancellation :=
      le_mul_of_one_le_left cancellationNonnegative oneLeMultiplicity
    _ = degree * (multiplicity / degree * cancellation) := by field_simp [degreePositive.ne']
    _ ≤ degree * (height / precision + (selectedCount.choose 2 : ℝ) * (finiteLog / degree)) :=
      mul_le_mul_of_nonneg_left normalizedLoss degreePositive.le
    _ = degree * height / precision + (selectedCount.choose 2 : ℝ) * finiteLog := by
      field_simp [degreePositive.ne', precisionNonzero]

-- Project 03 · P.M11841 · lines 15–111 · w019465 · adapted
theorem stepBoundFromAnInfiniteFrame {A R : ℕ → ℕ → ℕ → ℕ}
    {gapDenominator : ℕ → ℕ}
    (proximity : UniformZeroSumProximityBound A)
    (zeroBounds : ExponentialPolynomialZeroBounds R)
    (nontorsionGap : NonTorsionHeightLowerBound gapDenominator)
    (chooseFrame : infinitePlaceSumFrameBound)
    (selectTerms : nonvanishingTermSelection)
    (termHeights : selectedTermHeightBounds)
    (errorBudget : exponentialSumErrorEstimate) :
    InfinitePlaceExponentialSumBounds (exponentialSumThreshold A R gapDenominator) := by
  intro n e d t atLeastTwoBases K _ _ fieldDegree α P nondegenerate degreeBound k aboveThreshold w i evaluatedNonzero
  have discriminantLogNonnegative : 0 ≤ Real.log |(discr K : ℝ)| := log_abs_discr_nonneg30
  have totalHeightNonnegative : 0 ≤ exponentialPolynomialHeight e α P :=
    add_nonneg (form_height_nonneg α) (Finset.sum_nonneg fun _ _ => form_height_nonneg _)
  -- The effective threshold leaves enough room to discard just the zero terms.
  set heightBudget : ℝ := 1 + exponentialPolynomialHeight e α P + Real.log |(discr K : ℝ)| with heightBudgetEq
  have heightBudgetAtLeastOne : 1 ≤ heightBudget := by linarith
  have degreeAtLeastOne : 1 ≤ d := by rw [← fieldDegree]; exact Module.finrank_pos
  have aboveSubsumThreshold : ((maxSubsumBound R n e d : ℝ) + 1) * heightBudget ≤ k := by
    have h := multiplyThresholdOfSmallerBound (lower := maxSubsumBound R n e d + 1)
      (by simp only [exponentialSumThreshold]; omega) (by linarith) aboveThreshold
    push_cast at h; exact h
  obtain ⟨m, ι, injective, retainedCoefficientsNonzero, includesEveryNonzero,
    sumOfRetainedTerms, retainedTermsNonzero, sumNonzero, noProperVanishingSum⟩ :=
    selectTerms R zeroBounds K n e d fieldDegree α P nondegenerate degreeBound k
      aboveSubsumThreshold ⟨i, evaluatedNonzero⟩
  obtain ⟨chosenTerm, rfl⟩ := includesEveryNonzero i evaluatedNonzero
  obtain ⟨weightedBaseHeightAtLeastOne, retainedHeightUpper, indexBoundWhenSeveralTerms,
    ⟨T, capturesUnequalValues, finitePlaceBudget⟩, evaluationLower, -,
    evaluationBudgetNonnegative, evaluationBudgetUpper⟩ :=
    termHeights gapDenominator nontorsionGap K n e d fieldDegree atLeastTwoBases α P
      nondegenerate degreeBound k m ι injective retainedCoefficientsNonzero
  set retained := selectedExponentialTerms α P ι k with retainedEq
  set evaluationBudget := polynomialEvalHeightBound e α P k with evaluationBudgetEq
  have oneRetainedTerm : 1 ≤ m := chosenTerm.pos
  have retainedCountLeBaseCount : m ≤ n := by simpa using Fintype.card_le_of_injective ι injective
  have baseHeightNonnegative : 0 ≤ absoluteLogProjectiveHeight α := by
    by_contra h; push_neg at h; nlinarith [show (0 : ℝ) ≤ gapDenominator d from Nat.cast_nonneg _]
  have indexNonnegative : (0 : ℝ) ≤ k := Nat.cast_nonneg _
  have errorThresholdLe :
      exponentialSumErrorThreshold (maxAdjustedSubspaceBound A n d t) (gapDenominator d) n e d t ≤
        exponentialSumThreshold A R gapDenominator n e d t := by
    simp only [exponentialSumThreshold]; omega
  -- A nonpositive cancellation loss needs only the evaluation error budget.
  have evaluationOnly : (d : ℝ) * evaluationBudget ≤ 1 / ((t : ℝ) + 1) * k * absoluteLogProjectiveHeight α := by
    have noCancellation := (errorBudget _ _ (gapDenominator d) n e d t 1 k
      heightBudget evaluationBudget 0 (absoluteLogProjectiveHeight α) 0 0 errorThresholdLe
      aboveThreshold degreeAtLeastOne le_rfl (by omega) heightBudgetAtLeastOne
      evaluationBudgetNonnegative le_rfl (by linarith) weightedBaseHeightAtLeastOne
      (by push_cast; nlinarith) (fun impossible => absurd impossible (by norm_num))
      (mul_nonneg (by positivity) (by linarith))).2
    simpa only [mul_zero, zero_div, add_zero] using noCancellation
  rw [sumOfRetainedTerms]
  have sumPositive : 0 < w (∑ l, retained l) := InfinitePlace.pos_iff.mpr sumNonzero
  have chosenTermPositive : 0 < w (retained chosenTerm) := InfinitePlace.pos_iff.mpr (retainedTermsNonzero chosenTerm)
  have chosenTermBelowNorm : w (retained chosenTerm) ≤ infiniteNorm2 w retained :=
    le_ciSup (f := fun j => w (retained j)) (Set.finite_range _).bddAbove chosenTerm
  have normPositive : 0 < infiniteNorm2 w retained := lt_of_lt_of_le chosenTermPositive chosenTermBelowNorm
  set cancellation := Real.log (infiniteNorm2 w retained / w (∑ l, retained l)) with cancellationEq
  have combinedLossLeBudget :
      (d : ℝ) * evaluationBudget + cancellation ≤
        1 / ((t : ℝ) + 1) * k * absoluteLogProjectiveHeight α := by
    rcases le_or_gt cancellation 0 with cancellationSign | cancellationSign
    · linarith only [cancellationSign, evaluationOnly]
    have severalRetainedTerms : 2 ≤ m := by
      by_contra hm
      obtain rfl : m = 1 := by omega
      have h1 : infiniteNorm2 w retained = w (∑ l, retained l) := by
        simp only [infiniteNorm2, Fin.sum_univ_one]; exact ciSup_unique
      rw [cancellationEq, h1, div_self (ne_of_gt sumPositive), Real.log_one] at cancellationSign
      exact lt_irrefl _ cancellationSign
    -- Link the selected terms by adjoining the negative of their sum.
    set zeroSumVector : Fin (m + 1) → K := Fin.cons (-(∑ l, retained l)) retained with zeroSumVectorEq
    have tailIsRetained : (fun j : Fin m => zeroSumVector j.succ) = retained := funext fun j => by simp [zeroSumVectorEq]
    have relationSumsToZero : ∑ j, zeroSumVector j = 0 := by simp [zeroSumVectorEq, Fin.sum_cons]
    have scalarBudget := errorBudget _ _ (gapDenominator d) n e d t m k heightBudget evaluationBudget 0
      (absoluteLogProjectiveHeight α) (absoluteLogProjectiveHeight retained) (Real.log (placesNormProduct T))
      errorThresholdLe aboveThreshold degreeAtLeastOne oneRetainedTerm retainedCountLeBaseCount
      heightBudgetAtLeastOne evaluationBudgetNonnegative le_rfl (by linarith)
      weightedBaseHeightAtLeastOne retainedHeightUpper indexBoundWhenSeveralTerms (by linarith)
    have subspaceApplies : (A m d (4 * d * (t + 1)) : ℝ) * hhNonneg2 (sumAndCoordinateForms (K := K) m) <
        absoluteLogProjectiveHeight (fun j : Fin m => zeroSumVector j.succ) := by
      rw [tailIsRetained, sum_coordinate_forms_discriminant_identity K m]
      have hle : A m d (4 * d * (t + 1)) ≤ maxAdjustedSubspaceBound A n d t :=
        Finset.le_sup (f := fun m => A m d (4 * d * (t + 1))) (Finset.mem_range.mpr (by omega))
      have hle' : (A m d (4 * d * (t + 1)) : ℝ) ≤ maxAdjustedSubspaceBound A n d t := by exact_mod_cast hle
      calc (A m d (4 * d * (t + 1)) : ℝ) * (1 + Real.log |(discr K : ℝ)|)
          ≤ (maxAdjustedSubspaceBound A n d t : ℝ) * heightBudget := mul_le_mul hle' (by linarith) (by linarith) (Nat.cast_nonneg _)
        _ < absoluteLogProjectiveHeight retained := scalarBudget.1 severalRetainedTerms
    -- The same frame has a lower bound from its construction and an upper
    -- bound from the zero-sum subspace estimate.
    obtain ⟨archIndex, finiteIndex, frameIndependent, frameLower⟩ :=
      chooseFrame K m severalRetainedTerms retained retainedTermsNonzero sumNonzero T capturesUnequalValues w
    have frameUpper := proximity m d (4 * d * (t + 1)) severalRetainedTerms K fieldDegree
      zeroSumVector relationSumsToZero noProperVanishingSum subspaceApplies T archIndex finiteIndex frameIndependent
    rw [tailIsRetained] at frameUpper
    have degreeCast : (Module.finrank ℚ K : ℝ) = d := by rw [fieldDegree]
    rw [degreeCast] at frameLower frameUpper
    have degreePositive : (0 : ℝ) < d := by exact_mod_cast degreeAtLeastOne
    have lossFromSubspace : cancellation ≤
        (d : ℝ) * absoluteLogProjectiveHeight retained / (((4 * d * (t + 1) : ℕ) : ℝ) + 1) +
          (m.choose 2 : ℝ) * Real.log (placesNormProduct T) :=
      unweightPositiveCancellation degreePositive (by positivity) InfinitePlace.one_le_mult
        cancellationSign.le (frameLower.trans frameUpper)
    linarith only [lossFromSubspace, scalarBudget.2]
  -- Put back the evaluated coefficient and exponentiate the two losses.
  have termLower : w (α (ι chosenTerm)) ^ k * Real.exp (-(d * evaluationBudget)) ≤ infiniteNorm2 w retained := by
    have h1 : w (retained chosenTerm) = w ((P (ι chosenTerm)).eval (k : K)) * w (α (ι chosenTerm)) ^ k := by
      simp only [retainedEq, selectedExponentialTerms, map_mul, map_pow]
    calc
      w (α (ι chosenTerm)) ^ k * Real.exp (-(d * evaluationBudget)) ≤
          w (α (ι chosenTerm)) ^ k * w ((P (ι chosenTerm)).eval (k : K)) :=
        mul_le_mul_of_nonneg_left (evaluationLower w chosenTerm) (pow_nonneg (apply_nonneg _ _) _)
      _ = w (retained chosenTerm) := by rw [h1]; ring
      _ ≤ infiniteNorm2 w retained := chosenTermBelowNorm
  have sumFromCancellation : w (∑ l, retained l) = infiniteNorm2 w retained * Real.exp (-cancellation) := by
    rw [Real.exp_neg, cancellationEq, Real.exp_log (div_pos normPositive sumPositive)]; field_simp
  rw [sumFromCancellation]
  calc w (α (ι chosenTerm)) ^ k * Real.exp (-(1 / ((t : ℝ) + 1)) * k * absoluteLogProjectiveHeight α)
      ≤ w (α (ι chosenTerm)) ^ k * Real.exp (-(d * evaluationBudget)) * Real.exp (-cancellation) := by
        rw [mul_assoc (w (α (ι chosenTerm)) ^ k), ← Real.exp_add]
        exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (pow_nonneg (apply_nonneg _ _) _)
    _ ≤ infiniteNorm2 w retained * Real.exp (-cancellation) := mul_le_mul_of_nonneg_right termLower (Real.exp_pos _).le

/-- Specialize the original infinite-place estimate with the readable frame
of P.M33259. The other six input estimates are unchanged. -/
theorem infinitePlaceStepBoundWithReadableFrame {A R : ℕ → ℕ → ℕ → ℕ}
    {gapDenominator : ℕ → ℕ}
    (proximity : UniformZeroSumProximityBound A)
    (zeroBounds : ExponentialPolynomialZeroBounds R)
    (nontorsionGap : NonTorsionHeightLowerBound gapDenominator)
    (selectTerms : nonvanishingTermSelection)
    (termHeights : selectedTermHeightBounds)
    (errorBudget : exponentialSumErrorEstimate) :
    InfinitePlaceExponentialSumBounds (exponentialSumThreshold A R gapDenominator) :=
  stepBoundFromAnInfiniteFrame proximity zeroBounds nontorsionGap
    InfinitePlaceSumFrameTeaching.infinitePlaceFrameFromMaxCoordinate selectTerms termHeights errorBudget

end InfinitePlaceStepTeaching
