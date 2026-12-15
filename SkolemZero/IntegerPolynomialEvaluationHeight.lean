import P.Roth.E.ExponentialZeroHeightBoundParameters
import P.Roth.I.IntegerLinearCombinationHeight

/-!
# Height of an integer evaluation: count the powers exactly

Regard the evaluation as an integer linear combination of the coefficient
vector padded through degree `e`. The weights are `1, k, …, k^e`. Their
supremum is exactly `(max 1 |k|)^e`:
the first weight attains it when `|k| ≤ 1`, the last when `1 ≤ |k|`.
Only the last step enlarges the radius to the archived choice `|k| + 1`.
-/

namespace SkolemZeroTeaching
open ArithmeticCore.Roth2.Subspace2 NumberField

private def integerPowers (degree : ℕ) (point : ℤ) : Fin (degree + 1) → ℤ :=
  fun j => point ^ (j : ℕ)

private theorem integerPowersNonzero (degree : ℕ) (point : ℤ) :
    integerPowers degree point ≠ 0 := by
  intro allZero
  have constantWeight := congrFun allZero (0 : Fin (degree + 1))
  simp [integerPowers] at constantWeight

/-- The two endpoints determine the exact size of the vector of powers,
including the constant weight when the evaluation point is zero. -/
private theorem integerPowersSupNorm (degree : ℕ) (point : ℤ) :
    intSupNorm (integerPowers degree point) = (max 1 |(point : ℝ)|) ^ degree := by
  unfold intSupNorm
  apply le_antisymm
  · refine ciSup_le fun j => ?_
    simp only [integerPowers, Int.cast_pow, abs_pow]
    calc
      |(point : ℝ)| ^ (j : ℕ) ≤ (max 1 |(point : ℝ)|) ^ (j : ℕ) :=
        pow_le_pow_left₀ (abs_nonneg _) (le_max_right _ _) _
      _ ≤ (max 1 |(point : ℝ)|) ^ degree :=
        pow_le_pow_right₀ (le_max_left _ _) (Nat.lt_succ_iff.mp j.isLt)
  · rcases le_total 1 |(point : ℝ)| with pointLarge | pointSmall
    · rw [max_eq_right pointLarge]
      refine le_ciSup_of_le (Finite.bddAbove_range _) (Fin.last degree) ?_
      simp [integerPowers, Int.cast_pow, abs_pow]
    · rw [max_eq_left pointSmall, one_pow]
      refine le_ciSup_of_le (Finite.bddAbove_range _) (0 : Fin (degree + 1)) ?_
      simp [integerPowers]

private theorem evalAtIntegerAsWeightedSum {K : Type} [Field K]
    (degree : ℕ) (P : Polynomial K) (degreeBound : P.natDegree ≤ degree) (point : ℤ) :
    P.eval (point : K) =
      ∑ j : Fin (degree + 1), P.coeff j * ((integerPowers degree point j : ℤ) : K) := by
  rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le degreeBound)]
  simp only [integerPowers, Int.cast_pow]
  exact (Fin.sum_univ_eq_sum_range (fun j => P.coeff j * (point : K) ^ j) (degree + 1)).symm

/-- Separate the height of the padded coefficients from the exact logarithmic
cost of the integer weights. -/
private theorem integerEvaluationHeightAtExactRadius
    (K : Type) [Field K] [NumberField K] (degree : ℕ) (P : Polynomial K)
    (degreeBound : P.natDegree ≤ degree) (point : ℤ) :
    formHeight2 ![P.eval (point : K)] ≤
      formHeight2 (fun j : Fin (degree + 1) => P.coeff j) +
      (degree : ℝ) * Real.log (max 1 |(point : ℝ)|) + Real.log ((degree : ℝ) + 1) := by
  have heightWithWeights :
      formHeight2 ![P.eval (point : K)] ≤
        formHeight2 (fun j : Fin (degree + 1) => P.coeff j) +
          Real.log (((degree + 1 : ℕ) : ℝ) * intSupNorm (integerPowers degree point)) := by
    rw [evalAtIntegerAsWeightedSum degree P degreeBound point]
    exact form_height_int_linear_comb_le K (degree + 1) _ _ (integerPowersNonzero degree point)
  have sizePositive : (0 : ℝ) < ((degree + 1 : ℕ) : ℝ) :=
    Nat.cast_pos.mpr (Nat.succ_pos _)
  have radiusPositive : (0 : ℝ) < max 1 |(point : ℝ)| :=
    zero_lt_one.trans_le (le_max_left _ _)
  have exactLogCost :
      Real.log (((degree + 1 : ℕ) : ℝ) * intSupNorm (integerPowers degree point)) =
        (degree : ℝ) * Real.log (max 1 |(point : ℝ)|) + Real.log ((degree : ℝ) + 1) := by
    rw [integerPowersSupNorm, Real.log_mul sizePositive.ne' (pow_pos radiusPositive degree).ne',
      Real.log_pow, Nat.cast_succ, add_comm]
  simpa only [exactLogCost, add_assoc] using heightWithWeights

-- Project 03 · P.M97467 · lines 12–41 · w750351 · adapted
/-- In the archived height bound, the radius is enlarged to `|k| + 1`. -/
theorem integerPolynomialEvaluationHeight : IntegerEvalHeightBound := by
  intro K _ _ degree P degreeBound point
  have heightAtExactRadius := integerEvaluationHeightAtExactRadius K degree P degreeBound point
  have exactRadiusPositive : (0 : ℝ) < max 1 |(point : ℝ)| :=
    zero_lt_one.trans_le (le_max_left _ _)
  have compareRadii : max 1 |(point : ℝ)| ≤ |(point : ℝ)| + 1 :=
    max_le (by linarith only [abs_nonneg (point : ℝ)]) (le_add_of_nonneg_right zero_le_one)
  have compareLogCosts :
      (degree : ℝ) * Real.log (max 1 |(point : ℝ)|) ≤
        (degree : ℝ) * Real.log (|(point : ℝ)| + 1) :=
    mul_le_mul_of_nonneg_left (Real.log_le_log exactRadiusPositive compareRadii) (Nat.cast_nonneg _)
  exact heightAtExactRadius.trans (add_le_add (add_le_add le_rfl compareLogCosts) le_rfl)

end SkolemZeroTeaching
