import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.LinearAlgebra.Pi

/-!
A linear map pulls each target variable back to a degree-at-most-one
polynomial in the source variables. This controls degrees monomial by
monomial; the pullback evaluates by applying the linear map first.
-/

set_option autoImplicit false

noncomputable section

open MvPolynomial
open scoped BigOperators

namespace LinearPolynomialPullback

private def coordinatePolynomial {k : Type} [Field k] {N M : ℕ}
    (f : (Fin M → k) →ₗ[k] Fin N → k) (i : Fin N) : MvPolynomial (Fin M) k :=
  ∑ j : Fin M, f (fun l => if j = l then 1 else 0) i • X j

private theorem coordinateDegreeLeOne {k : Type} [Field k] {N M : ℕ}
    (f : (Fin M → k) →ₗ[k] Fin N → k) (i : Fin N) :
    (coordinatePolynomial f i).totalDegree ≤ 1 := by
  refine totalDegree_finsetSum_le fun j _ => ?_
  exact (totalDegree_smul_le _ _).trans (totalDegree_X j).le

private theorem evaluateCoordinate {k : Type} [Field k] {N M : ℕ}
    (f : (Fin M → k) →ₗ[k] Fin N → k) (x : Fin M → k) (i : Fin N) :
    eval x (coordinatePolynomial f i) = f x i := by
  rw [f.pi_apply_eq_sum_univ x]
  simp [coordinatePolynomial, mul_comm]

private theorem degreeOfSubstitutionLe {k : Type} [Field k] {N M : ℕ}
    (coordinates : Fin N → MvPolynomial (Fin M) k)
    (degreeLeOne : ∀ i, (coordinates i).totalDegree ≤ 1) (P : MvPolynomial (Fin N) k) :
    (aeval coordinates P).totalDegree ≤ P.totalDegree := by
  rw [aeval_def, eval₂_eq]
  refine totalDegree_finsetSum_le fun exponent inSupport => ?_
  have productDegree :
      (∏ i ∈ exponent.support, coordinates i ^ exponent i).totalDegree ≤
        ∑ i ∈ exponent.support, exponent i := by
    refine (totalDegree_finsetProd _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    calc
      (coordinates i ^ exponent i).totalDegree ≤ exponent i * (coordinates i).totalDegree :=
        totalDegree_pow _ _
      _ ≤ exponent i * 1 := Nat.mul_le_mul_left _ (degreeLeOne i)
      _ = exponent i := Nat.mul_one _
  -- A scalar coefficient adds no degree; the sum of exponents of every
  -- monomial in the support is bounded by the original total degree.
  calc
    _ ≤ (C (P.coeff exponent) : MvPolynomial (Fin M) k).totalDegree +
        (∏ i ∈ exponent.support, coordinates i ^ exponent i).totalDegree :=
      totalDegree_mul _ _
    _ ≤ 0 + ∑ i ∈ exponent.support, exponent i := by
      rw [totalDegree_C]
      exact Nat.add_le_add_left productDegree _
    _ ≤ P.totalDegree := by
      rw [zero_add]
      exact le_totalDegree inSupport

/-- Linear substitution does not raise total degree and commutes with evaluation. -/
theorem existsLinearPullback {k : Type} [Field k] {N M : ℕ}
    (f : (Fin M → k) →ₗ[k] Fin N → k) :
    ∃ u : MvPolynomial (Fin N) k →ₐ[k] MvPolynomial (Fin M) k,
      ∀ P, (u P).totalDegree ≤ P.totalDegree ∧ ∀ x, eval x (u P) = eval (f x) P := by
  refine ⟨aeval (coordinatePolynomial f), fun P =>
    ⟨degreeOfSubstitutionLe _ (coordinateDegreeLeOne f) P, fun x => ?_⟩⟩
  have evaluatedCoordinates : (fun i => eval x (coordinatePolynomial f i)) = f x :=
    funext (evaluateCoordinate f x)
  exact (comp_aeval_apply _ (aeval x) P).trans
    (congrArg (fun values => eval values P) evaluatedCoordinates)

end LinearPolynomialPullback
