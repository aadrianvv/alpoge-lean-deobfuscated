import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Prediction from two heavy modes

When one side is not concentrated, predict from the other side. When
both sides are concentrated, the observed sum decides how to reserve
the score mass: either one large reserve at the compatible mode, or
two equal reserves for the two possible single misses.

Source: Alpöge, Anonymous, and Claude, project 03, `P.M79585`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section

namespace ErdosSzemerediTeaching

open scoped Classical

-- Project 03 · P.M79585 · lines 45–49 · w542286
/-- The archived predictor. For an incompatible sum the two reserved
candidates are the left mode and the reflection of the right mode. -/
def tinyEntropyPredictionScore {G : Type} [AddCommGroup G] (δ u v : ℝ)
    (leftMode rightMode : G) (leftLaw rightLaw : G → ℝ) (s g : G) : ℝ :=
  if ¬ u ≤ δ then rightLaw (s - g)
  else if ¬ v ≤ δ then leftLaw g
  else if s = leftMode + rightMode then
    (if g = leftMode then 1 - (u + v) else (u + v) * leftLaw g)
  else if g = s - rightMode then 1 / 3 else if g = leftMode then 1 / 3 else leftLaw g / 3

section Kernel

variable {G : Type} [AddCommGroup G] {δ u v : ℝ} {leftMode rightMode : G}
variable {leftLaw rightLaw : G → ℝ}

private theorem scoreFromRight (hLarge : ¬ u ≤ δ) (s g : G) :
    tinyEntropyPredictionScore δ u v leftMode rightMode leftLaw rightLaw s g = rightLaw (s - g) := by
  simp [tinyEntropyPredictionScore, hLarge]

private theorem scoreFromLeft (hLeftSmall : u ≤ δ) (hRightLarge : ¬ v ≤ δ) (s g : G) :
    tinyEntropyPredictionScore δ u v leftMode rightMode leftLaw rightLaw s g = leftLaw g := by
  simp [tinyEntropyPredictionScore, hLeftSmall, hRightLarge]

private theorem scoreWhenBothConfident (hLeftSmall : u ≤ δ) (hRightSmall : v ≤ δ) (s g : G) :
    tinyEntropyPredictionScore δ u v leftMode rightMode leftLaw rightLaw s g =
      if s = leftMode + rightMode then (if g = leftMode then 1 - (u + v) else (u + v) * leftLaw g)
      else if g = s - rightMode then 1 / 3 else if g = leftMode then 1 / 3 else leftLaw g / 3 := by
  simp [tinyEntropyPredictionScore, hLeftSmall, hRightSmall]

-- Project 03 · P.M79585 · lines 54–57 · w282293 · adapted
theorem tinyEntropyScoreNonnegative (hδ : δ ≤ 1 / 4) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hLeftLaw : ∀ g, 0 ≤ leftLaw g) (hRightLaw : ∀ g, 0 ≤ rightLaw g) (s g : G) :
    0 ≤ tinyEntropyPredictionScore δ u v leftMode rightMode leftLaw rightLaw s g := by
  by_cases hLeftSmall : u ≤ δ
  · by_cases hRightSmall : v ≤ δ
    · by_cases hCompatible : s = leftMode + rightMode
      · by_cases hAtMode : g = leftMode
        · have hReserve : 0 ≤ 1 - (u + v) := by linarith
          simpa [tinyEntropyPredictionScore, hLeftSmall, hRightSmall, hCompatible, hAtMode] using hReserve
        · simpa [tinyEntropyPredictionScore, hLeftSmall, hRightSmall, hCompatible, hAtMode] using
            mul_nonneg (add_nonneg hu hv) (hLeftLaw g)
      · simp only [tinyEntropyPredictionScore, hLeftSmall, hRightSmall, hCompatible,
          not_true_eq_false, ite_false]
        split_ifs
        · norm_num
        · norm_num
        · exact div_nonneg (hLeftLaw g) (by norm_num)
    · simpa [tinyEntropyPredictionScore, hLeftSmall, hRightSmall] using hLeftLaw g
  · simpa [tinyEntropyPredictionScore, hLeftSmall] using hRightLaw (s - g)

omit [AddCommGroup G] in
private theorem singleReserveMassLe (T : Finset G) (mode : G) {reserve : ℝ}
    (hReserve : 0 ≤ reserve) :
    (∑ g ∈ T, if g = mode then reserve else 0) ≤ reserve := by
  rw [Finset.sum_ite_eq']
  split_ifs
  · exact le_rfl
  · exact hReserve

-- Project 03 · P.M79585 · lines 59–95 · w403055 · adapted
/-- The score is a subprobability on every finite list of candidate outcomes.
A reserved candidate replaces its fallback score rather than adding to it. -/
theorem tinyEntropyScoreSumLeOne (hδ : δ ≤ 1 / 4) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hLeftLaw : ∀ g, 0 ≤ leftLaw g)
    (hLeftMass : ∀ T : Finset G, ∑ g ∈ T, leftLaw g ≤ 1)
    (hRightMass : ∀ T : Finset G, ∑ g ∈ T, rightLaw g ≤ 1)
    (s : G) (T : Finset G) :
    (∑ g ∈ T, tinyEntropyPredictionScore δ u v leftMode rightMode leftLaw rightLaw s g) ≤ 1 := by
  by_cases hLeftSmall : u ≤ δ
  · by_cases hRightSmall : v ≤ δ
    · by_cases hCompatible : s = leftMode + rightMode
      · have hReserve : 0 ≤ 1 - (u + v) := by linarith
        -- One reserve of size 1 - (u + v), and at most u + v in fallback mass.
        calc
          _ ≤ ∑ g ∈ T, ((if g = leftMode then 1 - (u + v) else 0) + (u + v) * leftLaw g) := by
            refine Finset.sum_le_sum fun g _ => ?_
            rw [scoreWhenBothConfident hLeftSmall hRightSmall, ite_eq_left hCompatible]
            by_cases hAtMode : g = leftMode
            · simp only [ite_eq_left hAtMode]
              exact le_add_of_nonneg_right (mul_nonneg (add_nonneg hu hv) (hLeftLaw g))
            · simp only [ite_eq_right hAtMode, zero_add, le_rfl]
          _ = (∑ g ∈ T, if g = leftMode then 1 - (u + v) else 0) +
              (u + v) * ∑ g ∈ T, leftLaw g := by rw [Finset.sum_add_distrib, ← Finset.mul_sum]
          _ ≤ (1 - (u + v)) + (u + v) * 1 := by
            exact add_le_add (singleReserveMassLe T leftMode hReserve)
              (mul_le_mul_of_nonneg_left (hLeftMass T) (add_nonneg hu hv))
          _ = 1 := by ring
      · -- Two reserves of one third, and at most one third in fallback mass.
        calc
          _ ≤ ∑ g ∈ T, ((if g = s - rightMode then 1 / 3 else 0) +
                (if g = leftMode then 1 / 3 else 0) + leftLaw g / 3) := by
            refine Finset.sum_le_sum fun g _ => ?_
            have hFallback : 0 ≤ leftLaw g / 3 := div_nonneg (hLeftLaw g) (by norm_num)
            rw [scoreWhenBothConfident hLeftSmall hRightSmall, ite_eq_right hCompatible]
            by_cases hAtRightCandidate : g = s - rightMode
            · simp only [ite_eq_left hAtRightCandidate]
              split_ifs <;> linarith
            · simp only [ite_eq_right hAtRightCandidate, zero_add]
              split_ifs <;> linarith
          _ = (∑ g ∈ T, if g = s - rightMode then 1 / 3 else 0) +
                (∑ g ∈ T, if g = leftMode then 1 / 3 else 0) +
                (∑ g ∈ T, leftLaw g) / 3 := by
            rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_div]
          _ ≤ (1 / 3 + 1 / 3) + 1 / 3 := by
            have hThird : (0 : ℝ) ≤ 1 / 3 := by norm_num
            exact add_le_add (add_le_add (singleReserveMassLe T (s - rightMode) hThird)
              (singleReserveMassLe T leftMode hThird)) (div_le_div_of_nonneg_right (hLeftMass T) (by norm_num))
          _ = 1 := by norm_num
    · simpa [tinyEntropyPredictionScore, hLeftSmall, hRightSmall] using hLeftMass T
  · -- Reflection is injective on the possible outcomes: it preserves the budget.
    simp only [tinyEntropyPredictionScore, hLeftSmall, not_false_eq_true, ite_true]
    rw [← Finset.sum_image (f := rightLaw) (s := T) (g := fun g => s - g)
      (fun a _ b _ hab => sub_right_injective hab)]
    exact hRightMass _

-- Project 03 · P.M79585 · lines 97–105 · w974208 · adapted
/-- The observed pair has a positive score, including on an off-mode fallback.
Unlike the nonnegativity lemma, this needs no hypothesis `0 ≤ u`. -/
theorem tinyEntropyObservedScorePositive (hδ : δ ≤ 1 / 4) (hv : 0 ≤ v) {g y : G}
    (hg : 0 < leftLaw g) (hy : 0 < rightLaw y) (hOffMode : g ≠ leftMode → leftLaw g ≤ u) :
    0 < tinyEntropyPredictionScore δ u v leftMode rightMode leftLaw rightLaw (g + y) g := by
  by_cases hLeftSmall : u ≤ δ
  · by_cases hRightSmall : v ≤ δ
    · rw [scoreWhenBothConfident hLeftSmall hRightSmall]
      by_cases hCompatible : g + y = leftMode + rightMode
      · rw [ite_eq_left hCompatible]
        by_cases hAtMode : g = leftMode
        · rw [ite_eq_left hAtMode]
          linarith
        · rw [ite_eq_right hAtMode]
          have hTail : 0 < u + v := (hg.trans_le (hOffMode hAtMode)).trans_le
            (le_add_of_nonneg_right hv)
          exact mul_pos hTail hg
      · rw [ite_eq_right hCompatible]
        split_ifs
        · norm_num
        · norm_num
        · exact div_pos hg (by norm_num)
    · rw [scoreFromLeft hLeftSmall hRightSmall]
      exact hg
  · rw [scoreFromRight hLeftSmall, add_sub_cancel_left]
    exact hy

-- Project 03 · P.M79585 · lines 28–35 · w006603 · adapted
private theorem cheapLossAtLargeReserve {t : ℝ} (ht : 0 ≤ t) (hHalf : t ≤ 1 / 2) :
    -Real.log (1 - t) ≤ 2 * t := by
  have hReserve : 0 < 1 - t := by linarith
  have hLog := Real.log_le_sub_one_of_pos (inv_pos.mpr hReserve)
  rw [Real.log_inv] at hLog
  have hReciprocal : (1 - t)⁻¹ ≤ 1 + 2 * t := by
    rw [inv_eq_one_div, div_le_iff₀ hReserve]
    nlinarith
  linarith

private theorem rightModeIsReflectedCandidate {g y m : G} :
    g = g + y - m ↔ y = m := by
  constructor
  · intro h
    exact add_left_cancel (sub_eq_iff_eq_add.mp h.symm)
  · intro h
    rw [h]
    abel

-- Project 03 · P.M79585 · lines 112–168 · w820709 · adapted
/-- The exact sample loss bound used by the tiny-entropy calculation.
The factors of one keep the original two-side expectation formula. -/
theorem tinyEntropyScoreLogLoss (hδ : δ ≤ 1 / 4) (hu : 0 ≤ u) (hv : 0 ≤ v) {g y : G}
    (hg : 0 < leftLaw g) (hgOne : leftLaw g ≤ 1) (hy : 0 < rightLaw y) (hyOne : rightLaw y ≤ 1)
    (hOffMode : g ≠ leftMode → leftLaw g ≤ u) :
    -Real.log (tinyEntropyPredictionScore δ u v leftMode rightMode leftLaw rightLaw (g + y) g) ≤
      (if u ≤ δ then 0 else 1) * -Real.log (rightLaw y) +
      -Real.log (leftLaw g) * (if v ≤ δ then 0 else 1) +
      ((if u ≤ δ then 2 * u else 0) + Real.log 3 * (if u ≤ δ ∧ g ≠ leftMode then 1 else 0)) * 1 +
      1 * ((if v ≤ δ then 2 * v else 0) + Real.log 3 * (if v ≤ δ ∧ y ≠ rightMode then 1 else 0)) +
      2 * -Real.log (leftLaw g) * (if v ≤ δ ∧ y ≠ rightMode then 1 else 0) := by
  have hLeftLoss : 0 ≤ -Real.log (leftLaw g) := neg_nonneg.mpr (Real.log_nonpos hg.le hgOne)
  have hRightLoss : 0 ≤ -Real.log (rightLaw y) := neg_nonneg.mpr (Real.log_nonpos hy.le hyOne)
  have hLogThree : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num)
  have hThirdCost : -Real.log (1 / 3 : ℝ) = Real.log 3 := by
    rw [one_div, Real.log_inv, neg_neg]
  by_cases hLeftSmall : u ≤ δ
  · by_cases hRightSmall : v ≤ δ
    · rw [scoreWhenBothConfident hLeftSmall hRightSmall]
      simp only [hLeftSmall, hRightSmall, true_and, ite_true, zero_mul, mul_zero, zero_add,
        mul_one, one_mul]
      by_cases hCompatible : g + y = leftMode + rightMode
      · rw [ite_eq_left hCompatible]
        by_cases hAtLeftMode : g = leftMode
        · -- A compatible sum cannot leave just one of the two modes.
          have hAtRightMode : y = rightMode := add_left_cancel (hAtLeftMode ▸ hCompatible)
          have hCheap := cheapLossAtLargeReserve (add_nonneg hu hv)
            (show u + v ≤ 1 / 2 by linarith)
          simp only [ite_eq_left hAtLeftMode, ite_eq_right (not_not.mpr hAtLeftMode),
            ite_eq_right (not_not.mpr hAtRightMode), mul_zero, add_zero]
          linarith
        · have hRightMiss : y ≠ rightMode := fun h => hAtLeftMode (add_right_cancel (h ▸ hCompatible))
          have hObservedLe : leftLaw g ≤ u + v := (hOffMode hAtLeftMode).trans (le_add_of_nonneg_right hv)
          have hPositiveTail := hg.trans_le hObservedLe
          have hLogTail := Real.log_le_log hg hObservedLe
          -- A compatible nonmode needs two misses; the tail score costs at
          -- most twice the left log loss because u + v ≥ leftLaw g.
          simp only [ite_eq_right hAtLeftMode, ite_eq_left hAtLeftMode, ite_eq_left hRightMiss, mul_one]
          rw [Real.log_mul hPositiveTail.ne' hg.ne']
          linarith
      · rw [ite_eq_right hCompatible]
        by_cases hAtRightMode : y = rightMode
        · have hReflect : g = g + y - rightMode := rightModeIsReflectedCandidate.mpr hAtRightMode
          have hLeftMiss : g ≠ leftMode := fun h => hCompatible (by rw [h, hAtRightMode])
          simp only [ite_eq_left hReflect, hThirdCost, ite_eq_left hLeftMiss,
            ite_eq_right (not_not.mpr hAtRightMode), mul_zero, add_zero, mul_one]
          linarith
        · have hReflectMiss : g ≠ g + y - rightMode := fun h =>
            hAtRightMode (rightModeIsReflectedCandidate.mp h)
          rw [ite_eq_right hReflectMiss]
          by_cases hAtLeftMode : g = leftMode
          · simp only [ite_eq_left hAtLeftMode, hThirdCost, ite_eq_right (not_not.mpr hAtLeftMode),
              ite_eq_left hAtRightMode, mul_zero, add_zero, mul_one]
            linarith
          · -- Neither of the two reserved candidates is the true outcome.
            simp only [ite_eq_right hAtLeftMode, ite_eq_left hAtLeftMode, ite_eq_left hAtRightMode, mul_one]
            rw [Real.log_div hg.ne' (by norm_num)]
            linarith
    · -- A large right tail uses the left law directly.
      rw [scoreFromLeft hLeftSmall hRightSmall]
      by_cases hAtLeftMode : g = leftMode <;>
        simp [hLeftSmall, hRightSmall, hAtLeftMode] <;> linarith
  · -- A large left tail uses the right law at the reflected outcome.
    rw [scoreFromRight hLeftSmall, add_sub_cancel_left]
    by_cases hRightSmall : v ≤ δ <;> by_cases hAtRightMode : y = rightMode <;>
      simp [hLeftSmall, hRightSmall, hAtRightMode] <;> linarith

end Kernel

end ErdosSzemerediTeaching
