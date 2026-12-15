import Mathlib.Algebra.MvPolynomial.Eval
import Notes.PolynomialFieldGenerator.Generator
import Notes.PolynomialQuotientDescent.Descend

/-!
The polynomial field generator is a common inner factor of the two
coordinates. A rational expression for that generator in the original
coordinates becomes an inverse of the new parameter after canceling
substitution by the nonconstant inner factor.
-/

set_option autoImplicit false

open Polynomial
open scoped Polynomial

namespace PolynomialFieldGenerator

variable {K : Type*} [Field K]

private theorem evaluateAtPolynomialImage (r c : K[X]) :
    aeval (algebraMap K[X] (RatFunc K) c) r =
      algebraMap K[X] (RatFunc K) (r.comp c) := by
  rw [Polynomial.comp_eq_aeval]
  simpa using
    Polynomial.aeval_algHom_apply (IsScalarTower.toAlgHom K K[X] (RatFunc K)) c r

private theorem evaluatePairAtImages (P : MvPolynomial (Fin 2) K) (p q : K[X]) :
    MvPolynomial.aeval (fun i => algebraMap K[X] (RatFunc K) (![p, q] i)) P =
      algebraMap K[X] (RatFunc K) (MvPolynomial.aeval ![p, q] P) :=
  (MvPolynomial.comp_aeval_apply (f := ![p, q])
    (IsScalarTower.toAlgHom K K[X] (RatFunc K)) P).symm

/-- Substitution by c commutes with evaluating a polynomial at the two coordinates. -/
private theorem evaluatePairAfterComposition (P : MvPolynomial (Fin 2) K) (p q c : K[X]) :
    MvPolynomial.aeval ![p.comp c, q.comp c] P = (MvPolynomial.aeval ![p, q] P).comp c := by
  let substitute : K[X] →ₐ[K] K[X] := aeval c
  have coordinates :
      (fun i : Fin 2 => substitute (![p, q] i)) = ![p.comp c, q.comp c] := by
    funext i
    fin_cases i <;> rfl
  change MvPolynomial.aeval ![p.comp c, q.comp c] P =
    substitute (MvPolynomial.aeval ![p, q] P)
  simpa only [coordinates] using
    (MvPolynomial.comp_aeval_apply (f := ![p, q]) substitute P).symm

private theorem compositionByNonconstantInjective {c : K[X]} (nonconstant : 0 < c.natDegree) :
    Function.Injective (fun f : K[X] => f.comp c) := by
  intro f g imagesAgree
  change f.comp c = g.comp c at imagesAgree
  apply sub_eq_zero.mp
  have differenceVanishes : (f - g).comp c = 0 := by
    rw [sub_comp, imagesAgree, sub_self]
  rcases comp_eq_zero_iff.mp differenceVanishes with equal | ⟨_, cConstant⟩
  · exact equal
  · rw [cConstant, natDegree_C] at nonconstant
    exact (lt_irrefl 0 nonconstant).elim

-- Project 07 · P.M32942 · lines 192–202 · adapted

/-- A polynomial in the generated field is a polynomial in the chosen generator. -/
private theorem polynomialMemberFactors {p q c u : K[X]} (nonconstant : 0 < c.natDegree)
    (fieldGenerator :
      polynomialPairField p q = IntermediateField.adjoin K {algebraMap K[X] (RatFunc K) c})
    (belongs : algebraMap K[X] (RatFunc K) u ∈ polynomialPairField p q) :
    ∃ w : K[X], u = w.comp c := by
  rw [fieldGenerator, IntermediateField.mem_adjoin_simple_iff] at belongs
  obtain ⟨r, s, ratio⟩ := belongs
  rw [evaluateAtPolynomialImage, evaluateAtPolynomialImage] at ratio
  have injection := IsFractionRing.injective K[X] (RatFunc K)
  by_cases denominatorZero : s.comp c = 0
  · -- The adjoin witness is allowed to use a zero denominator, since division is total.
    refine ⟨0, ?_⟩
    rw [denominatorZero, map_zero, div_zero] at ratio
    rw [zero_comp]
    exact injection (by rw [ratio, map_zero])
  · apply PolynomialQuotientDescent.existsPolynomialComposition (r := r) nonconstant _ denominatorZero
    apply injection
    rw [map_mul, ratio, div_mul_cancel₀ _ ((map_ne_zero_iff _ injection).mpr denominatorZero)]

-- Project 07 · P.M32942 · lines 203–217 · adapted

/-- Write the generator as a quotient of polynomials in the two original coordinates. -/
private theorem rationalWitnessForGenerator {p q c : K[X]} (nonconstant : 0 < c.natDegree)
    (belongs : algebraMap K[X] (RatFunc K) c ∈ polynomialPairField p q) :
    ∃ (A B : MvPolynomial (Fin 2) K), MvPolynomial.aeval ![p, q] B ≠ 0 ∧
      MvPolynomial.aeval ![p, q] A = c * MvPolynomial.aeval ![p, q] B := by
  rw [IntermediateField.mem_adjoin_range_iff] at belongs
  obtain ⟨A, B, ratio⟩ := belongs
  rw [evaluatePairAtImages, evaluatePairAtImages] at ratio
  have injection := IsFractionRing.injective K[X] (RatFunc K)
  have denominatorNonzero : MvPolynomial.aeval ![p, q] B ≠ 0 := by
    intro h
    rw [h, map_zero, div_zero] at ratio
    have cZero : c = 0 := injection (by rw [ratio, map_zero])
    rw [cZero, natDegree_zero] at nonconstant
    exact lt_irrefl 0 nonconstant
  refine ⟨A, B, denominatorNonzero, injection ?_⟩
  rw [map_mul, ratio, div_mul_cancel₀ _ ((map_ne_zero_iff _ injection).mpr denominatorNonzero)]

-- Project 07 · P.M32942 · lines 186–228 · adapted

/-- Factor both coordinates through one nonconstant polynomial and recover the new parameter rationally. -/
theorem existsCommonRightFactorWithInverse {p q : K[X]}
    (oneNonconstant : 0 < p.natDegree ∨ 0 < q.natDegree) :
    ∃ (c p₁ q₁ : K[X]) (A B : MvPolynomial (Fin 2) K), 0 < c.natDegree ∧
      p = p₁.comp c ∧ q = q₁.comp c ∧
      MvPolynomial.aeval ![p₁, q₁] B ≠ 0 ∧
      MvPolynomial.aeval ![p₁, q₁] A = X * MvPolynomial.aeval ![p₁, q₁] B := by
  obtain ⟨c, nonconstant, fieldGenerator⟩ := existsPolynomialGenerator oneNonconstant
  have generatorBelongs : algebraMap K[X] (RatFunc K) c ∈ polynomialPairField p q := by
    rw [fieldGenerator]
    exact IntermediateField.mem_adjoin_simple_self K _
  have pBelongs : algebraMap K[X] (RatFunc K) p ∈ polynomialPairField p q :=
    IntermediateField.subset_adjoin _ _ ⟨0, rfl⟩
  have qBelongs : algebraMap K[X] (RatFunc K) q ∈ polynomialPairField p q :=
    IntermediateField.subset_adjoin _ _ ⟨1, rfl⟩
  obtain ⟨p₁, hp⟩ := polynomialMemberFactors nonconstant fieldGenerator pBelongs
  obtain ⟨q₁, hq⟩ := polynomialMemberFactors nonconstant fieldGenerator qBelongs
  obtain ⟨A, B, originalDenominatorNonzero, originalCross⟩ :=
    rationalWitnessForGenerator nonconstant generatorBelongs
  have transport (P : MvPolynomial (Fin 2) K) :
      (MvPolynomial.aeval ![p₁, q₁] P).comp c = MvPolynomial.aeval ![p, q] P := by
    rw [← evaluatePairAfterComposition, ← hp, ← hq]
  have denominatorNonzero : MvPolynomial.aeval ![p₁, q₁] B ≠ 0 := by
    intro h
    have hB := transport B
    rw [h, zero_comp] at hB
    exact originalDenominatorNonzero hB.symm
  -- Cancel the common substitution to recover X, not c, on the new coordinates.
  have inverseAfterSubstitution :
      (MvPolynomial.aeval ![p₁, q₁] A).comp c =
        (X * MvPolynomial.aeval ![p₁, q₁] B).comp c := by
    rw [transport A, mul_comp, X_comp, transport B]
    exact originalCross
  have inverseIdentity : MvPolynomial.aeval ![p₁, q₁] A = X * MvPolynomial.aeval ![p₁, q₁] B :=
    compositionByNonconstantInjective nonconstant inverseAfterSubstitution
  exact ⟨c, p₁, q₁, A, B, nonconstant, hp, hq, denominatorNonzero, inverseIdentity⟩

end PolynomialFieldGenerator
