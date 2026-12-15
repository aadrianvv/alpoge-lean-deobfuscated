import Mathlib.Algebra.Polynomial.Bivariate

/-!
For `Φ ∣ c(Y) - c(X)`, assume `c(X)` is a nonconstant coefficient of `Φ`.
Switching the variables makes the degree of `c` visible in an outer
coefficient of the switched divisor. The switched quotient must then
have degree zero in both variables, so it is a nonzero scalar.
-/

set_option autoImplicit false

open Polynomial
open scoped Polynomial

namespace PolynomialDifferenceDivisibility

variable {K : Type*} [Field K]

-- Project 07 · P.M64172 · lines 16–30 · adapted

/-- Switching variables transposes the two indices of a coefficient. -/
theorem coefficientSwap (p : K[X][X]) (j k : ℕ) :
    ((Bivariate.swap p).coeff j).coeff k = (p.coeff k).coeff j := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add, coeff_add, hp, hq]
  | monomial n f =>
    induction f using Polynomial.induction_on' with
    | add f g hf hg => simp only [map_add, coeff_add, hf, hg]
    | monomial m a =>
      rw [Bivariate.swap_monomial_monomial]
      by_cases hm : m = j <;> by_cases hn : n = k <;> simp [coeff_monomial, hm, hn]

theorem degreeOfDifference (c : K[X]) :
    (c.map C - C c).natDegree = c.natDegree := by
  rw [natDegree_sub_C, natDegree_map_eq_of_injective C_injective]

private theorem coefficientDegreeSeenAfterSwap {Φ : K[X][X]} {c : K[X]} {i : ℕ}
    (isCoefficient : Φ.coeff i = c) (nonzero : c ≠ 0) :
    c.natDegree ≤ (Bivariate.swap Φ).natDegree := by
  apply le_natDegree_of_ne_zero
  intro outerZero
  have cornerZero := congrArg (fun q : K[X] => q.coeff i) outerZero
  simp only [coefficientSwap, isCoefficient, coeff_zero] at cornerZero
  exact (leadingCoeff_ne_zero.mpr nonzero) cornerZero

/--
If the left factor already accounts for the product's outer degree then
the right factor is outer-constant. If the product's leading coefficient
is a scalar, comparing inner degrees makes that right factor a scalar too.
-/
private theorem rightFactorIsScalar {P Q D : K[X][X]} {a : K}
    (product : D = P * Q) (productNonzero : D ≠ 0)
    (degreeUsed : D.natDegree ≤ P.natDegree) (leadingScalar : D.leadingCoeff = C a) :
    ∃ b : K, b ≠ 0 ∧ Q = C (C b) := by
  have leftNonzero : P ≠ 0 := by
    intro h
    exact productNonzero (by simp [product, h])
  have rightNonzero : Q ≠ 0 := by
    intro h
    exact productNonzero (by simp [product, h])
  -- Additivity of outer degree leaves no room for an outer power in Q.
  have outerDegreeZero : Q.natDegree = 0 := by
    rw [product, natDegree_mul leftNonzero rightNonzero] at degreeUsed
    omega
  have leftLeadingNonzero := leadingCoeff_ne_zero.mpr leftNonzero
  have rightLeadingNonzero := leadingCoeff_ne_zero.mpr rightNonzero
  -- Apply the same degree accounting inside the two leading coefficients.
  have leadingProduct : P.leadingCoeff * Q.leadingCoeff = C a := by
    rw [← leadingCoeff_mul, ← product, leadingScalar]
  have innerDegreesSumZero : P.leadingCoeff.natDegree + Q.leadingCoeff.natDegree = 0 := by
    rw [← natDegree_mul leftLeadingNonzero rightLeadingNonzero, leadingProduct, natDegree_C]
  have innerDegreeZero : Q.leadingCoeff.natDegree = 0 := by omega
  let b := Q.leadingCoeff.coeff 0
  have innerConstant : Q.leadingCoeff = C b := eq_C_of_natDegree_eq_zero innerDegreeZero
  have bNonzero : b ≠ 0 := by
    intro h
    exact rightLeadingNonzero (by simp [innerConstant, h])
  have outerConstant : Q = C Q.leadingCoeff := by
    have leadingIsConstantCoeff : Q.leadingCoeff = Q.coeff 0 := by
      rw [leadingCoeff, outerDegreeZero]
    rw [leadingIsConstantCoeff]
    exact eq_C_of_natDegree_eq_zero outerDegreeZero
  exact ⟨b, bNonzero, outerConstant.trans (congrArg C innerConstant)⟩

-- Project 07 · P.M64172 · lines 32–87 · adapted

/-- A nonconstant coefficient cannot outgrow the outer degree of this divisor. -/
theorem coefficientDegreeLe {Φ : K[X][X]} {c : K[X]} {i : ℕ}
    (isCoefficient : Φ.coeff i = c) (isNonconstant : 0 < c.natDegree)
    (divides : Φ ∣ c.map C - C c) : c.natDegree ≤ Φ.natDegree := by
  let D : K[X][X] := c.map C - C c
  obtain ⟨Q, hFactor⟩ := divides
  have product : D = Φ * Q := hFactor
  have degreeD : D.natDegree = c.natDegree := degreeOfDifference c
  have cNonzero : c ≠ 0 := by
    intro h
    simp [h] at isNonconstant
  have DNonzero : D ≠ 0 := by
    intro h
    rw [h, natDegree_zero] at degreeD
    exact (Nat.ne_of_gt isNonconstant) degreeD.symm
  -- The outer leading term of c(Y) has scalar coefficient; c(X) cannot reach it.
  have leadingD : D.leadingCoeff = C c.leadingCoeff := by
    rw [leadingCoeff, degreeD, show D = c.map C - C c from rfl, coeff_sub,
      coeff_C_of_ne_zero (Nat.ne_of_gt isNonconstant), sub_zero, coeff_map]
    rfl
  -- Swapping reverses the sign of the difference but does not change its degree.
  have swappedD : Bivariate.swap D = -D := by
    change Bivariate.swap (c.map C - C c) = -(c.map C - C c)
    rw [map_sub, Bivariate.swap_C, Bivariate.swap_map_C, neg_sub]
  have swappedProduct : Bivariate.swap D = Bivariate.swap Φ * Bivariate.swap Q := by
    rw [product, map_mul]
  have swappedNonzero : Bivariate.swap D ≠ 0 := by
    simpa [swappedD] using DNonzero
  have swappedDegreeUsed : (Bivariate.swap D).natDegree ≤ (Bivariate.swap Φ).natDegree := by
    rw [swappedD, natDegree_neg, degreeD]
    exact coefficientDegreeSeenAfterSwap isCoefficient cNonzero
  have swappedLeadingScalar : (Bivariate.swap D).leadingCoeff = C (-c.leadingCoeff) := by
    rw [swappedD, leadingCoeff_neg, leadingD, map_neg]
  obtain ⟨b, bNonzero, quotientScalarAfterSwap⟩ :=
    rightFactorIsScalar swappedProduct swappedNonzero swappedDegreeUsed swappedLeadingScalar
  have quotientScalar : Q = C (C b) := by
    rw [← Bivariate.swap_swap_apply Q, quotientScalarAfterSwap, Bivariate.swap_C_C]
  have innerScalarNonzero : (C b : K[X]) ≠ 0 := by
    simpa using bNonzero
  have sameDegree : D.natDegree = Φ.natDegree := by
    rw [product, quotientScalar, natDegree_mul_C innerScalarNonzero]
  exact (degreeD.symm.trans sameDegree).le

end PolynomialDifferenceDivisibility
