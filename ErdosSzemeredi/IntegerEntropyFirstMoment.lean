import ErdosSzemeredi.ConditionalCrossEntropy

/-!
# Entropy of an integer variable from its first absolute moment

Write `M` for the expected absolute value. A symmetric geometric reference law
with ratio `(M + 1) / (M + 2)` uses total mass at most one with the archive's
normalizer. The cross-entropy bound, applied to a constant observation, bounds
entropy by the resulting expected log loss.

Adapted from the Alpöge–Anonymous–Claude archive, project-03, `P.M05842` 14–127.
The main argument reuses the teaching cross-entropy theorem rather than
repeating the sum of logarithmic tangent inequalities.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3

namespace ErdosSzemerediTeaching

open ArithmeticResults.SumProduct2 (FiniteDistribution)
open scoped Classical

variable {Ω α : Type}

-- Project 03 · P.M05842 · lines 14–36 · w779051 · adapted geometric-series estimate
private theorem integerGeometricMassLe (s : Finset ℤ) {r : ℝ} (hNonnegative : 0 ≤ r)
    (hDecay : r < 1) : ∑ j ∈ s, r ^ j.natAbs ≤ 2 / (1 - r) := by
  have hNatSum (indices : Finset ℕ) : ∑ n ∈ indices, r ^ n ≤ 1 / (1 - r) := by
    rw [one_div, ← tsum_geometric_of_lt_one hNonnegative hDecay]
    exact (summable_geometric_of_lt_one hNonnegative hDecay).sum_le_tsum indices
      fun n _ => pow_nonneg hNonnegative n
  have hOneSign (indices : Finset ℤ)
      (hSign : (∀ j ∈ indices, 0 ≤ j) ∨ (∀ j ∈ indices, j < 0)) :
      ∑ j ∈ indices, r ^ j.natAbs ≤ 1 / (1 - r) := by
    have hAbsInjective : ∀ a ∈ indices, ∀ b ∈ indices, a.natAbs = b.natAbs → a = b := by
      intro a ha b hb hAbs
      rcases Int.natAbs_eq_natAbs_iff.mp hAbs with hEq | hOpposite
      · exact hEq
      · rcases hSign with hNonnegativeSide | hNegativeSide
        · have haNonnegative := hNonnegativeSide a ha
          have hbNonnegative := hNonnegativeSide b hb
          omega
        · have haNegative := hNegativeSide a ha
          have hbNegative := hNegativeSide b hb
          omega
    rw [← Finset.sum_image hAbsInjective]
    exact hNatSum _
  rw [← Finset.sum_filter_add_sum_filter_not s (fun j => 0 ≤ j)]
  calc
    _ ≤ 1 / (1 - r) + 1 / (1 - r) :=
      add_le_add (hOneSign _ (Or.inl fun j hj => (Finset.mem_filter.mp hj).2))
        (hOneSign _ (Or.inr fun j hj => lt_of_not_ge (Finset.mem_filter.mp hj).2))
    _ = _ := by ring

/-- Adjoining a constant coordinate neither changes the observed fibres nor contributes entropy. -/
private theorem entropyConditionedOnUnit (μ : FiniteDistribution Ω) (X : Ω → α)
    (hμ : μ.IsProbability) : μ.condEntropy X (fun _ => ()) = μ.partitionEntropy X := by
  let _ : DecidableEq Unit := fun a b => Classical.propDecidable (a = b)
  let _ : DecidableEq (α × Unit) := fun a b => Classical.propDecidable (a = b)
  have hSupport : μ.supp.Nonempty := by
    by_contra hEmpty
    have hSuppEmpty : μ.supp = ∅ := Finset.not_nonempty_iff_eq_empty.mp hEmpty
    have hMass := hμ.2
    rw [hSuppEmpty, Finset.sum_empty] at hMass
    exact zero_ne_one hMass
  have hUnitEntropy : μ.partitionEntropy (fun _ : Ω => ()) = 0 := by
    unfold FiniteDistribution.partitionEntropy
    rw [Finset.image_const hSupport (), Finset.sum_singleton]
    have hMassOne : μ.hProb2 (fun _ : Ω => () = ()) = 1 := by
      simpa [FiniteDistribution.hProb2] using hμ.2
    rw [hMassOne]
    simp [Real.negMulLog]
  have hPairEntropy : μ.partitionEntropy (fun ω => (X ω, ())) = μ.partitionEntropy X := by
    let withUnit (a : α) : α × Unit := (a, ())
    have hImage : μ.supp.image (fun ω => (X ω, ())) = (μ.supp.image X).image withUnit :=
      (Finset.image_image (s := μ.supp) (f := X) (g := withUnit)).symm
    have hInjective : Function.Injective withUnit := fun _ _ h => congrArg Prod.fst h
    unfold FiniteDistribution.partitionEntropy
    rw [hImage, Finset.sum_image (fun _ _ _ _ h => hInjective h)]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp only [withUnit, Prod.mk.injEq, and_true]
  rw [FiniteDistribution.condEntropy, hPairEntropy, hUnitEntropy, sub_zero]

-- Project 03 · P.M05842 · lines 58–127 · w701199 · adapted
/-- The entropy of an integer-valued variable is bounded by the logarithm of
one plus its first absolute moment, with additive constant three. -/
theorem integerEntropyLeLogFirstMoment (μ : FiniteDistribution Ω) (J : Ω → ℤ)
    (hμ : μ.IsProbability) :
    μ.partitionEntropy J ≤ 3 + Real.log (1 + μ.expect2 (fun ω => |(J ω : ℝ)|)) := by
  let _ : DecidableEq ℤ := fun a b => Classical.propDecidable (a = b)
  let M := μ.expect2 (fun ω => |(J ω : ℝ)|)
  have hMoment : 0 ≤ M := Finset.sum_nonneg fun ω _ => mul_nonneg (hμ.1 ω) (abs_nonneg _)
  let r : ℝ := (M + 1) / (M + 2)
  have hDecayPositive : 0 < r := by dsimp [r]; positivity
  have hDecay : r < 1 := by
    change (M + 1) / (M + 2) < 1
    rw [div_lt_one (by linarith)]
    linarith
  let normalizer : ℝ := 2 * (M + 2)
  have hNormalizerPositive : 0 < normalizer := by dsimp [normalizer]; positivity
  let q (j : ℤ) : ℝ := r ^ j.natAbs / normalizer
  have hQPositive (j : ℤ) : 0 < q j := by dsimp [q, normalizer]; positivity

  -- A geometric law on each sign gives enough mass for this normalizer.
  have hDenominator : M + 2 ≠ 0 := by positivity
  have hComplementaryDecay : 1 - r = 1 / (M + 2) := by
    change 1 - (M + 1) / (M + 2) = 1 / (M + 2)
    field_simp [hDenominator]
    ring
  have hQMass : ∑ j ∈ μ.supp.image J, q j ≤ 1 := by
    simp only [q, ← Finset.sum_div]
    refine (div_le_one hNormalizerPositive).mpr ?_
    have hGeometric := integerGeometricMassLe (μ.supp.image J) hDecayPositive.le hDecay
    rw [hComplementaryDecay] at hGeometric
    simpa [normalizer, div_div_eq_mul_div] using hGeometric

  -- A constant observation turns the conditional log-loss inequality into an ordinary one.
  have hEntropyLeLoss := conditionalEntropyLeExpectedLogLoss μ J (fun _ => ())
    (fun j _ => q j) hμ (fun _ _ _ _ _ _ => rfl)
    (fun _ _ j => (hQPositive j).le) (fun _ _ => by simpa using hQMass)
    (fun ω _ _ => hQPositive (J ω))
  rw [entropyConditionedOnUnit μ J hμ] at hEntropyLeLoss

  have hLogQ (j : ℤ) :
      -Real.log (q j) = Real.log normalizer + |(j : ℝ)| * Real.log (1 / r) := by
    change -Real.log (r ^ j.natAbs / normalizer) = _
    rw [Real.log_div (by positivity) hNormalizerPositive.ne', Real.log_pow,
      one_div, Real.log_inv, Nat.cast_natAbs, Int.cast_abs]
    ring
  have hExpectedLoss :
      (∑ ω ∈ μ.supp, μ.w ω * -Real.log (q (J ω))) =
        Real.log normalizer + M * Real.log (1 / r) := by
    calc
      _ = ∑ ω ∈ μ.supp,
          (μ.w ω * Real.log normalizer + (μ.w ω * |(J ω : ℝ)|) * Real.log (1 / r)) := by
        refine Finset.sum_congr rfl fun ω _ => ?_
        rw [hLogQ]
        ring
      _ = (∑ ω ∈ μ.supp, μ.w ω) * Real.log normalizer + M * Real.log (1 / r) := by
        simp only [Finset.sum_add_distrib, Finset.sum_mul, M, FiniteDistribution.expect2]
      _ = _ := by rw [hμ.2, one_mul]

  -- The decay penalty costs at most one, and the normalizer costs at most log (1 + M) + two.
  have hMomentPlusOne : 0 < M + 1 := by positivity
  have hInvDecay : 1 / r = (M + 2) / (M + 1) := by
    change 1 / ((M + 1) / (M + 2)) = (M + 2) / (M + 1)
    rw [one_div_div]
  have hLogInvDecay : Real.log (1 / r) ≤ 1 / (M + 1) := by
    rw [hInvDecay]
    have hLog := Real.log_le_sub_one_of_pos
      (show 0 < (M + 2) / (M + 1) by positivity)
    have hDifference : (M + 2) / (M + 1) - 1 = 1 / (M + 1) := by
      field_simp [hMomentPlusOne.ne']
      ring
    exact hLog.trans_eq hDifference
  have hDecayPenalty : M * Real.log (1 / r) ≤ 1 := by
    refine (mul_le_mul_of_nonneg_left hLogInvDecay hMoment).trans ?_
    rw [mul_one_div, div_le_one hMomentPlusOne]
    linarith
  have hNormalizerLe : normalizer ≤ 4 * (1 + M) := by dsimp [normalizer]; linarith
  have hLogFour : Real.log 4 ≤ 2 := by
    rw [show (4 : ℝ) = 2 * 2 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
    linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)]
  have hLogNormalizer : Real.log normalizer ≤ 2 + Real.log (1 + M) := by
    calc
      _ ≤ Real.log (4 * (1 + M)) := Real.log_le_log hNormalizerPositive hNormalizerLe
      _ = Real.log 4 + Real.log (1 + M) := Real.log_mul (by norm_num) (by positivity)
      _ ≤ _ := by linarith
  rw [hExpectedLoss] at hEntropyLeLoss
  change μ.partitionEntropy J ≤ 3 + Real.log (1 + M)
  linarith

end ErdosSzemerediTeaching
