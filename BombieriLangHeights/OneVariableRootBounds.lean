import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic

/-!
For a root of a one-variable integer polynomial, the leading term equals minus
the sum of the lower terms. Above absolute value one, all those terms are
controlled by the preceding power. The only place the two estimates differ is
in how they bound the sum: the ordinary triangle inequality adds budgets;
the ultrametric inequality takes their maximum.
-/

set_option autoImplicit false

namespace OneVariableRootBounds

open MvPolynomial Finset
open scoped BigOperators

variable {K : Type} [Field K]

private def termValue (H : MvPolynomial (Fin 1) ℤ) (x : K) (j : Fin 1 →₀ ℕ) : K :=
  (H.coeff j : K) * x ^ (j 0)

private theorem leadingTermIsNegativeRemainder
    (H : MvPolynomial (Fin 1) ℤ) (x : K)
    (root : aeval (fun _ => x) H = 0) {lead : Fin 1 →₀ ℕ} (inSupport : lead ∈ H.support) :
    termValue H x lead = -∑ j ∈ H.support.erase lead, termValue H x j := by
  have evalByTerms : aeval (fun _ => x) H = ∑ j ∈ H.support, termValue H x j := by
    rw [aeval_eq_eval₂Hom, coe_eval₂Hom, eval₂_eq']
    simp [termValue]
  rw [evalByTerms, ← Finset.add_sum_erase _ _ inSupport] at root
  exact eq_neg_of_add_eq_zero_left root

private theorem remainderHasLowerExponent {H : MvPolynomial (Fin 1) ℤ}
    {lead j : Fin 1 →₀ ℕ} (highest : ∀ i ∈ H.support, i 0 ≤ lead 0)
    (inRemainder : j ∈ H.support.erase lead) : j 0 < lead 0 := by
  refine lt_of_le_of_ne (highest j (Finset.mem_of_mem_erase inRemainder)) ?_
  intro sameExponent
  -- In one variable, equal exponents index the very same monomial.
  apply (Finset.ne_of_mem_erase inRemainder)
  exact Finsupp.ext fun i => by
    rw [Fin.fin_one_eq_zero i]
    exact sameExponent

private theorem boundRootFromRemainder [CharZero K]
    (H : MvPolynomial (Fin 1) ℤ) (x : K)
    (root : aeval (fun _ => x) H = 0) {lead : Fin 1 →₀ ℕ}
    (inSupport : lead ∈ H.support) (highest : ∀ i ∈ H.support, i 0 ≤ lead 0)
    (v : AbsoluteValue K ℝ) (budget : ℝ)
    (leadingCoeffLe : v (H.coeff lead : K) ≤ budget)
    (remainderLe : 1 < v x →
      v (∑ j ∈ H.support.erase lead, termValue H x j) ≤ budget * v x ^ (lead 0 - 1)) :
    v (H.coeff lead : K) * max (v x) 1 ≤ budget := by
  rcases le_or_gt (v x) 1 with small | large
  · simpa only [max_eq_right small, mul_one] using leadingCoeffLe
  rw [max_eq_left large.le]
  have cancellation := leadingTermIsNegativeRemainder H x root inSupport
  have positiveDegree : 0 < lead 0 := by
    by_contra notPositive
    have degreeZero : lead 0 = 0 := Nat.eq_zero_of_not_pos notPositive
    have emptyRemainder : ∑ j ∈ H.support.erase lead, termValue H x j = 0 := by
      refine Finset.sum_eq_zero fun j hj => ?_
      have impossible := remainderHasLowerExponent highest hj
      rw [degreeZero] at impossible
      exact False.elim (Nat.not_lt_zero _ impossible)
    rw [emptyRemainder, neg_zero] at cancellation
    simp only [termValue, degreeZero, pow_zero, mul_one, Int.cast_eq_zero] at cancellation
    exact (MvPolynomial.mem_support_iff.mp inSupport) cancellation
  have measuredCancellation := congrArg v cancellation
  simp only [termValue, map_mul, map_pow, AbsoluteValue.map_neg] at measuredCancellation
  have splitPower : v x ^ (lead 0) = v x * v x ^ (lead 0 - 1) := by
    rw [← pow_succ', Nat.sub_add_cancel positiveDegree]
  rw [splitPower, ← mul_assoc] at measuredCancellation
  -- Cancel the positive, common power; leave one factor of the root.
  exact le_of_mul_le_mul_right (measuredCancellation.le.trans (remainderLe large))
    (pow_pos (zero_lt_one.trans large) _)

private theorem ultrametricSumLe (v : AbsoluteValue K ℝ)
    (ultrametric : ∀ a b, v (a + b) ≤ max (v a) (v b))
    {ι : Type} (s : Finset ι) (f : ι → K) {budget : ℝ} (nonnegative : 0 ≤ budget)
    (eachTermLe : ∀ j ∈ s, v (f j) ≤ budget) : v (∑ j ∈ s, f j) ≤ budget := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using nonnegative
  | insert j s notIn ih =>
    rw [Finset.sum_insert notIn]
    exact (ultrametric _ _).trans (max_le
      (eachTermLe j (Finset.mem_insert_self j s))
      (ih fun i hi => eachTermLe i (Finset.mem_insert_of_mem hi)))

/-- The ordinary triangle inequality charges the sum of coefficient sizes. -/
theorem archimedeanBound [CharZero K]
    (H : MvPolynomial (Fin 1) ℤ) (x : K)
    (root : aeval (fun _ => x) H = 0) {lead : Fin 1 →₀ ℕ}
    (inSupport : lead ∈ H.support) (highest : ∀ i ∈ H.support, i 0 ≤ lead 0)
    (v : AbsoluteValue K ℝ) (vInt : ∀ z : ℤ, v z = |(z : ℝ)|) :
    |(H.coeff lead : ℝ)| * max (v x) 1 ≤ ∑ j ∈ H.support, |(H.coeff j : ℝ)| := by
  rw [← vInt (H.coeff lead)]
  apply boundRootFromRemainder H x root inSupport highest v
  · rw [vInt]
    exact Finset.single_le_sum (f := fun j => |(H.coeff j : ℝ)|) (fun _ _ => abs_nonneg _) inSupport
  · intro large
    calc
      v (∑ j ∈ H.support.erase lead, termValue H x j) ≤
          ∑ j ∈ H.support.erase lead, v (termValue H x j) :=
        AbsoluteValue.sum_le v _ _
      _ ≤ ∑ j ∈ H.support.erase lead, |(H.coeff j : ℝ)| * v x ^ (lead 0 - 1) := by
        refine Finset.sum_le_sum fun j hj => ?_
        rw [termValue, map_mul, map_pow, vInt]
        exact mul_le_mul_of_nonneg_left
          (pow_le_pow_right₀ large.le (Nat.le_sub_one_of_lt (remainderHasLowerExponent highest hj)))
          (abs_nonneg _)
      _ ≤ (∑ j ∈ H.support, |(H.coeff j : ℝ)|) * v x ^ (lead 0 - 1) := by
        rw [← Finset.sum_mul, Finset.sum_erase_eq_sub inSupport]
        exact mul_le_mul_of_nonneg_right (sub_le_self _ (abs_nonneg _)) (pow_nonneg (v.nonneg x) _)

/-- The ultrametric inequality needs only a common budget of one for the integer coefficients. -/
theorem nonarchimedeanBound [CharZero K]
    (H : MvPolynomial (Fin 1) ℤ) (x : K)
    (root : aeval (fun _ => x) H = 0) {lead : Fin 1 →₀ ℕ}
    (inSupport : lead ∈ H.support) (highest : ∀ i ∈ H.support, i 0 ≤ lead 0)
    (v : AbsoluteValue K ℝ) (ultrametric : ∀ a b, v (a + b) ≤ max (v a) (v b))
    (vInt : ∀ z : ℤ, v z ≤ 1) : v (H.coeff lead : K) * max (v x) 1 ≤ 1 := by
  apply boundRootFromRemainder H x root inSupport highest v 1 (vInt _)
  intro large
  rw [one_mul]
  refine ultrametricSumLe v ultrametric _ _ (pow_nonneg (v.nonneg x) _) fun j hj => ?_
  rw [termValue, map_mul, map_pow, ← one_mul (v x ^ (lead 0 - 1))]
  exact mul_le_mul (vInt _)
    (pow_le_pow_right₀ large.le (Nat.le_sub_one_of_lt (remainderHasLowerExponent highest hj)))
    (pow_nonneg (v.nonneg x) _) zero_le_one

end OneVariableRootBounds
