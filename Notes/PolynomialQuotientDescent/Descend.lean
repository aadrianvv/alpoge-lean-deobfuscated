import Mathlib.Algebra.Polynomial.FieldDivision

/-!
A polynomial that is a rational expression in a nonconstant polynomial
is actually a polynomial expression in it. The reduced denominator has
an explicit Bézout inverse after composition. Degree multiplication then
forces it to be a nonzero constant before composition as well.
-/

set_option autoImplicit false

open Polynomial
open scoped Polynomial

namespace PolynomialQuotientDescent

variable {K : Type*} [Field K]

private theorem nonzeroAfterComposition {f c : K[X]}
    (nonzero : f ≠ 0) (nonconstant : 0 < c.natDegree) : f.comp c ≠ 0 := by
  intro composedZero
  rcases comp_eq_zero_iff.mp composedZero with fZero | ⟨_, cConstant⟩
  · exact nonzero fZero
  · rw [cConstant, natDegree_C] at nonconstant
    exact lt_irrefl 0 nonconstant

/-- Bézout gives the inverse of the reduced denominator after substitution. -/
private theorem denominatorUnitAfterComposition {u r s c : K[X]}
    (coprime : IsCoprime r s) (crossEquation : u * s.comp c = r.comp c) :
    IsUnit (s.comp c) := by
  obtain ⟨a, b, bezout⟩ := coprime
  refine isUnit_iff_exists_inv'.mpr ⟨a.comp c * u + b.comp c, ?_⟩
  calc
    (a.comp c * u + b.comp c) * s.comp c =
        a.comp c * (u * s.comp c) + b.comp c * s.comp c := by rw [add_mul, mul_assoc]
    _ = a.comp c * r.comp c + b.comp c * s.comp c := by rw [crossEquation]
    _ = 1 := by
      simpa only [add_comp, mul_comp, one_comp] using
        congrArg (fun p : K[X] => p.comp c) bezout

-- Project 07 · P.M32942 · lines 152–184 · adapted

/-- A rational expression in a nonconstant polynomial, if polynomial, is polynomial in it. -/
theorem existsPolynomialComposition {u r s c : K[X]} (nonconstant : 0 < c.natDegree)
    (crossEquation : u * s.comp c = r.comp c) (denominatorNonzero : s.comp c ≠ 0) :
    ∃ q : K[X], u = q.comp c := by
  classical
  let _ : GCDMonoid K[X] := EuclideanDomain.gcdMonoid K[X]
  have sNonzero : s ≠ 0 := by
    intro h
    exact denominatorNonzero (by rw [h, zero_comp])
  let common := gcd r s
  let numerator := r / common
  let denominator := s / common
  have commonNonzero : common ≠ 0 :=
    fun h => sNonzero ((gcd_eq_zero_iff r s).mp h).2
  have reducedCoprime : IsCoprime numerator denominator :=
    isCoprime_div_gcd_div_gcd (p := r) sNonzero
  have numeratorFactor : r = common * numerator :=
    (EuclideanDomain.mul_div_cancel' commonNonzero (gcd_dvd_left r s)).symm
  have denominatorFactor : s = common * denominator :=
    (EuclideanDomain.mul_div_cancel' commonNonzero (gcd_dvd_right r s)).symm
  -- Cancel the original common factor only after proving its composition is nonzero.
  have reducedEquation : u * denominator.comp c = numerator.comp c := by
    apply mul_left_cancel₀ (nonzeroAfterComposition commonNonzero nonconstant)
    calc
      common.comp c * (u * denominator.comp c) =
          u * (common * denominator).comp c := by rw [mul_comp]; ac_rfl
      _ = u * s.comp c := by rw [← denominatorFactor]
      _ = r.comp c := crossEquation
      _ = common.comp c * numerator.comp c := by rw [← mul_comp, ← numeratorFactor]
  have denominatorUnit := denominatorUnitAfterComposition reducedCoprime reducedEquation
  have denominatorDegreeZero : denominator.natDegree = 0 := by
    have composedDegreeZero := natDegree_eq_zero_of_isUnit denominatorUnit
    rw [natDegree_comp] at composedDegreeZero
    exact (mul_eq_zero.mp composedDegreeZero).resolve_right (Nat.ne_of_gt nonconstant)
  let scalar := denominator.coeff 0
  have denominatorIsConstant : denominator = C scalar :=
    eq_C_of_natDegree_eq_zero denominatorDegreeZero
  have scalarNonzero : scalar ≠ 0 := by
    intro h
    simp [denominatorIsConstant, h] at denominatorUnit
  have reducedWithScalar : u * C scalar = numerator.comp c := by
    simpa only [denominatorIsConstant, C_comp] using reducedEquation
  have inverseScalarCancels : C scalar⁻¹ * C scalar = (1 : K[X]) := by
    rw [← map_mul, inv_mul_cancel₀ scalarNonzero, map_one]
  refine ⟨C scalar⁻¹ * numerator, ?_⟩
  calc
    u = (C scalar⁻¹ * C scalar) * u := by rw [inverseScalarCancels, one_mul]
    _ = C scalar⁻¹ * (u * C scalar) := by ac_rfl
    _ = C scalar⁻¹ * numerator.comp c := by rw [reducedWithScalar]
    _ = (C scalar⁻¹ * numerator).comp c := by rw [mul_comp, C_comp]

end PolynomialQuotientDescent
