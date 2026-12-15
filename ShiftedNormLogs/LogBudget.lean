import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# The logarithmic budget in the shifted-norm prime argument

The large parameter is best measured by `u = N / (2 * scale)`.
Then the main terms differ by `degree * N * (log u - 6)`. After dividing
by the positive common factor `2 * scale * degree`, it remains to pay for
`degree * log (3 * N)` using `u * (log u - 6)`.
-/

namespace ShiftedNormLogTeaching

-- Project 04 · P.M33539 · lines 6–52 · adapted
/-- The lower estimate dominates the upper budget beyond the given cutoff. -/
theorem logBudgetAtLargeShift {degree scale N : ℝ} (degreeGeOne : 1 ≤ degree)
    (scaleGeOne : 1 ≤ scale) (cutoff : 1000 * degree * scale ^ 2 ≤ N) :
    degree * N * (Real.log scale + 6) + 2 * scale * degree ^ 2 * Real.log (3 * N) <
      degree * N * Real.log (N / 2) := by
  have degreePos : 0 < degree := by linarith
  have scalePos : 0 < scale := by linarith
  have denominatorPos : 0 < 2 * scale := by positivity
  let u := N / (2 * scale)
  have NAsProduct : N = 2 * scale * u := calc
    N = u * (2 * scale) := (div_mul_cancel₀ N denominatorPos.ne').symm
    _ = 2 * scale * u := mul_comm _ _
  -- The one cutoff supplies a factor 500 against the degree, and u ≥ scale.
  have normalizedCutoff : 500 * degree * scale ≤ u := by
    change 500 * degree * scale ≤ N / (2 * scale)
    rw [le_div_iff₀ denominatorPos]
    calc
      500 * degree * scale * (2 * scale) = 1000 * degree * scale ^ 2 := by ring
      _ ≤ N := cutoff
  have degreeScaleLe : 500 * degree ≤ u := calc
    500 * degree = 500 * degree * 1 := (mul_one _).symm
    _ ≤ 500 * degree * scale := mul_le_mul_of_nonneg_left scaleGeOne (by positivity)
    _ ≤ u := normalizedCutoff
  have scaleLe : scale ≤ u := calc
    scale = 1 * scale := (one_mul _).symm
    _ ≤ (500 * degree) * scale :=
      mul_le_mul_of_nonneg_right (by linarith) scalePos.le
    _ ≤ u := normalizedCutoff
  have uGeFiveHundred : 500 ≤ u := by linarith
  have uPos : 0 < u := by linarith
  -- Compare 500 with 512 = 2^9 to certify log u ≥ 6.2.
  have log512 : Real.log 512 = 9 * Real.log 2 := by
    rw [show (512 : ℝ) = 2 ^ 9 by norm_num, Real.log_pow]
    norm_num
  have logRatioLower : -(3 / 125 : ℝ) ≤ Real.log (500 / 512) := by
    have supportingLine :=
      Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < 500 / 512 by norm_num)
    norm_num at supportingLine ⊢
    exact supportingLine
  have log500Split : Real.log 500 = Real.log 512 + Real.log (500 / 512) := by
    rw [← Real.log_mul (by norm_num) (by norm_num)]
    norm_num
  have log500Lower : (6.2 : ℝ) ≤ Real.log 500 := by
    rw [log500Split, log512]
    linarith [Real.log_two_gt_d9]
  have logULower : (6.2 : ℝ) ≤ Real.log u :=
    log500Lower.trans (Real.log_le_log (by norm_num) uGeFiveHundred)
  -- Use scale ≤ u to replace the two size logarithms by 2 log u.
  have penaltyLogBound : Real.log (3 * N) ≤ 5 + 2 * Real.log u := calc
    Real.log (3 * N) = Real.log 6 + Real.log scale + Real.log u := by
      rw [NAsProduct, show 3 * (2 * scale * u) = (6 * scale) * u by ring,
        Real.log_mul (by positivity) uPos.ne', Real.log_mul (by norm_num) scalePos.ne']
    _ ≤ 5 + 2 * Real.log u := by
      linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 6 by norm_num),
        Real.log_le_log scalePos scaleLe]
  have logHalfN : Real.log (N / 2) = Real.log scale + Real.log u := by
    rw [NAsProduct, show 2 * scale * u / 2 = scale * u by ring,
      Real.log_mul scalePos.ne' uPos.ne']
  have linearSlack : 5 + 2 * Real.log u < 500 * (Real.log u - 6) := by
    linarith
  have reducedBudget : degree * Real.log (3 * N) < u * (Real.log u - 6) := calc
    degree * Real.log (3 * N) ≤ degree * (5 + 2 * Real.log u) :=
      mul_le_mul_of_nonneg_left penaltyLogBound degreePos.le
    _ < degree * (500 * (Real.log u - 6)) :=
      mul_lt_mul_of_pos_left linearSlack degreePos
    _ = 500 * degree * (Real.log u - 6) := by ring
    _ ≤ u * (Real.log u - 6) :=
      mul_le_mul_of_nonneg_right degreeScaleLe (by linarith)
  have scaledBudget := mul_lt_mul_of_pos_left reducedBudget (show 0 < 2 * scale * degree by positivity)
  calc
    degree * N * (Real.log scale + 6) + 2 * scale * degree ^ 2 * Real.log (3 * N) =
        degree * N * (Real.log scale + 6) + (2 * scale * degree) * (degree * Real.log (3 * N)) := by ring
    _ < degree * N * (Real.log scale + 6) + (2 * scale * degree) * (u * (Real.log u - 6)) :=
      add_lt_add_of_le_of_lt (le_refl _) scaledBudget
    _ = degree * N * Real.log (N / 2) := by rw [logHalfN, NAsProduct]; ring

end ShiftedNormLogTeaching
