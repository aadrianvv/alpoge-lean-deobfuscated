import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith

/-!
# Absorb a logarithmic error in an exponent bound

The derivative of `t - log (1 + t^2)` is nonnegative: after multiplying by
`1 + t^2`, that assertion is exactly `0 ≤ (t - 1)^2`. This bounds
`log (1 + u)` by `sqrt u`. A second square then absorbs the mixed term
`b * sqrt u` into `(b^2 + u) / 2`.
-/

namespace SkolemZeroTeaching

private noncomputable def logGap (t : ℝ) : ℝ :=
  t - Real.log (1 + t ^ 2)

private theorem logGapHasDerivAt (t : ℝ) :
    HasDerivAt logGap (1 - 2 * t / (1 + t ^ 2)) t := by
  have insidePositive : 0 < 1 + t ^ 2 := by nlinarith only [sq_nonneg t]
  have insideDerivative : HasDerivAt (fun x : ℝ => 1 + x ^ 2) (2 * t) t := by
    simpa using (hasDerivAt_pow 2 t).const_add (1 : ℝ)
  exact (hasDerivAt_id t).sub (insideDerivative.log insidePositive.ne')

private theorem logGapMonotone : Monotone logGap := by
  refine monotone_of_deriv_nonneg (fun t => (logGapHasDerivAt t).differentiableAt) ?_
  intro t
  rw [(logGapHasDerivAt t).deriv]
  have denominatorPositive : 0 < 1 + t ^ 2 := by nlinarith only [sq_nonneg t]
  apply sub_nonneg.mpr
  apply (div_le_iff₀ denominatorPositive).mpr
  nlinarith only [sq_nonneg (t - 1)]

-- Project 03 · P.M31919 · lines 9–15 · w165188 · adapted
private theorem logAddOneLeSqrt {u : ℝ} (uNonnegative : 0 ≤ u) :
    Real.log (u + 1) ≤ Real.sqrt u := by
  have gapNonnegative : 0 ≤ Real.sqrt u - Real.log (1 + (Real.sqrt u) ^ 2) := by
    simpa [logGap] using logGapMonotone (Real.sqrt_nonneg u)
  rw [Real.sq_sqrt uNonnegative, add_comm 1 u] at gapNonnegative
  exact sub_nonneg.mp gapNonnegative

-- Project 03 · P.M31919 · lines 17–23 · w480583 · adapted
/-- The nonnegative logarithmic coefficient can be eliminated at the cost of
doubling the constant term and adding the square of that coefficient. -/
theorem absorbLogarithmicSelfBound :
    ∀ u a b : ℝ, 0 ≤ u → 0 ≤ b →
      u ≤ a + b * Real.log (u + 1) → u ≤ 2 * a + b ^ 2 := by
  intro u a b uNonnegative bNonnegative boundWithLog
  have boundWithSqrt : u ≤ a + b * Real.sqrt u :=
    boundWithLog.trans (add_le_add le_rfl
      (mul_le_mul_of_nonneg_left (logAddOneLeSqrt uNonnegative) bNonnegative))
  have absorbMixedTerm : b * Real.sqrt u ≤ (b ^ 2 + u) / 2 := by
    nlinarith only [sq_nonneg (b - Real.sqrt u), Real.sq_sqrt uNonnegative]
  linarith only [boundWithSqrt, absorbMixedTerm]

end SkolemZeroTeaching
