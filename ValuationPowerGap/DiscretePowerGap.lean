import Mathlib.Algebra.Order.GroupWithZero.Canonical
import Mathlib.Algebra.Order.Ring.Int

/-!
# Why powers skip valuation orders 1 through 6

A nonzero multiplicative valuation value is `WithZero.exp a` for an integer
`a`. For a normalized ratio whose value is at most one, `a ≤ 0`. Taking
the `n`th power multiplies `a` by `n`. We are comparing these integer
indices, not taking real logarithms.

In the four-term height argument, this leaves a gap after order zero.
The exceptional index `-8` also forces `n = 8`: an index at most `-2`
would become at most `-14`, and the only remaining negative index is `-1`.
-/

namespace FourTermValuationTeaching

-- Project 12 · P.M70134 · lines 12–34 · adapted
/-- A nonzero value at most one has a discrete gap after taking a power of
degree at least seven. The power can have additive index `-8` only in degree eight. -/
theorem powerGapAndOrderEight (value : WithZero (Multiplicative ℤ))
    (nonzero : value ≠ 0) (atMostOne : value ≤ 1) (degree : ℕ) (degreeGeSeven : 7 ≤ degree) :
    (value ^ degree = 1 ∨ value ^ degree ≤ WithZero.exp (-7 : ℤ)) ∧
      (value ^ degree = WithZero.exp (-8 : ℤ) → degree = 8) := by
  let index := WithZero.log value
  have asExp : WithZero.exp index = value := WithZero.exp_log nonzero
  have indexNonpos : index ≤ 0 := by
    apply WithZero.exp_le_exp.mp
    simpa only [asExp, WithZero.exp_zero] using atMostOne
  have degreeNonneg : (0 : ℤ) ≤ degree := by omega
  have powerAsExp : value ^ degree = WithZero.exp ((degree : ℤ) * index) := by
    rw [← asExp, ← WithZero.exp_nsmul, nsmul_eq_mul]
  constructor
  · -- Every negative integer index is at most -1.
    rcases eq_or_lt_of_le indexNonpos with indexZero | indexNeg
    · left
      rw [powerAsExp, indexZero, mul_zero, WithZero.exp_zero]
    · right
      rw [powerAsExp, WithZero.exp_le_exp]
      have indexAtMostNegOne : index ≤ -1 := by omega
      calc
        (degree : ℤ) * index ≤ (degree : ℤ) * (-1) :=
          mul_le_mul_of_nonneg_left indexAtMostNegOne degreeNonneg
        _ ≤ -7 := by omega
  · -- An index of -2 or below would overshoot -8.
    intro powerAtNegEight
    rw [powerAsExp, WithZero.exp_inj] at powerAtNegEight
    have indexAtLeastNegOne : -1 ≤ index := by
      by_contra tooSmall
      have indexAtMostNegTwo : index ≤ -2 := by omega
      have powerAtMostNegFourteen : (degree : ℤ) * index ≤ -14 := calc
        (degree : ℤ) * index ≤ (degree : ℤ) * (-2) :=
          mul_le_mul_of_nonneg_left indexAtMostNegTwo degreeNonneg
        _ ≤ -14 := by omega
      omega
    have indexNotZero : index ≠ 0 := by
      intro indexZero
      rw [indexZero, mul_zero] at powerAtNegEight
      omega
    have indexNegOne : index = -1 := by omega
    rw [indexNegOne, mul_neg_one] at powerAtNegEight
    omega

end FourTermValuationTeaching
