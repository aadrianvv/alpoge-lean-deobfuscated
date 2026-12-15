import Notes.CyclotomicIdealContraction.Contraction
import P.AdditionalResults.D.DiagonalModularPolynomialAndIntegrality
import P.AdditionalResults.I.InvariantPolynomialsInJ
import P.AdditionalResults.P.PrimeModularProductCyclotomicExpansion
import P.AdditionalResults.T.TranslationInvariantQExpansionDescent

/-!
# From a cyclotomic congruence to the diagonal modular congruence

The corrected diagonal modular product already has a q-expansion in
the cyclotomic ideal. Invariance descends that expansion to a polynomial
in j whose coefficients still lie in the ideal. An injective cast
identifies this polynomial with the integral correction. Contracting
its coefficients gives the required congruence over ℤ/lℤ.
-/

set_option autoImplicit false

namespace CyclotomicIdealContraction

open UpperHalfPlane Polynomial ModularForm ModularInvariant
open scoped MatrixGroups

local notation "A" => integralClosure ℤ ℂ

-- Project 04 · P.M15246 · lines 64–80 · adapted
private theorem integerPolynomialReducesToZero {l : ℕ} (hl : l.Prime) {ζ : A}
    (hζ : (ζ : ℂ) = Complex.exp (2 * Real.pi * Complex.I / l))
    {E : ℤ[X]} {P : A[X]}
    (sameOverComplex : P.map (algebraMap A ℂ) = E.map (Int.castRingHom ℂ))
    (inside : ∀ i, P.coeff i ∈ Ideal.span {1 - ζ}) :
    E.map (Int.castRingHom (ZMod l)) = 0 := by
  let _ : NeZero l := ⟨hl.ne_zero⟩
  have commute : (algebraMap A ℂ).comp (Int.castRingHom A) = Int.castRingHom ℂ :=
    Subsingleton.elim _ _
  have throughA : (E.map (Int.castRingHom A)).map (algebraMap A ℂ) =
      E.map (Int.castRingHom ℂ) := by
    rw [Polynomial.map_map, commute]
  have injective : Function.Injective (algebraMap A ℂ) := Subtype.val_injective
  -- Identify the whole polynomial in A[X], before looking at coefficients.
  have integralModel : P = E.map (Int.castRingHom A) :=
    Polynomial.map_injective (algebraMap A ℂ) injective (sameOverComplex.trans throughA.symm)
  ext i
  have inCyclotomicIdeal : ((E.coeff i : ℤ) : A) ∈ Ideal.span {1 - ζ} := by
    simpa only [integralModel, Polynomial.coeff_map, Int.coe_castRingHom] using inside i
  have divisible : (l : ℤ) ∣ E.coeff i :=
    primeDvdOfMemSpanOneSubZeta hl hζ inCyclotomicIdeal
  rw [Polynomial.coeff_map, Polynomial.coeff_zero]
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr divisible

-- Project 04 · P.M15246 · lines 42–84 · adapted
theorem diagonalModularPolyReduction {l : ℕ} (hl : l.Prime) :
    (diagonalModularPoly l).map (Int.castRingHom (ZMod l)) = -(X ^ l - X) ^ 2 := by
  classical
  let _ : NeZero l := ⟨hl.ne_zero⟩
  obtain ⟨ζ, hζ, c, coefficientsInIdeal, expansion⟩ := exists_corrected_product_expansion hl
  let E : ℤ[X] := diagonalModularPoly l + (X ^ l - X) ^ 2
  let evalAtJ (τ : ℍ) : ℂ := (E.map (Int.castRingHom ℂ)).eval (jInvariant τ)
  have evaluate (τ : ℍ) :
      (∏ x ∈ heckeReps l, (jInvariant τ - jInvariant (heckeAct x τ))) +
        (jInvariant τ ^ l - jInvariant τ) ^ 2 = evalAtJ τ := by
    rw [← eval_diagonalModularPoly]
    simp [evalAtJ, E]
  have qExpansionAtJ : HasQExpansionWithPole l (2 * l * l) c evalAtJ := by
    rwa [funext evaluate] at expansion
  have invariant (γ : SL(2, ℤ)) (τ : ℍ) : evalAtJ (γ • τ) = evalAtJ τ := by
    simp only [evalAtJ, jInvariant_smul]
  -- First descend the q-expansion to width one and reconstruct in A[X].
  have atWidthOne :=
    HasQExpansionWithPole.level_one_of_translation_invariant2 hl.pos
      (fun τ ↦ invariant ModularGroup.T τ) qExpansionAtJ
  obtain ⟨P, -, inside, evaluationP⟩ :=
    exists_polynomial_in_j_of_invariant (Ideal.span {1 - ζ}) one_pos invariant
      (fun n ↦ coefficientsInIdeal _) atWidthOne
  have sameOverComplex :
      P.map (algebraMap A ℂ) = E.map (Int.castRingHom ℂ) :=
    eq_of_eval_j_eq fun τ ↦ by
      rw [Polynomial.eval_map, ← Polynomial.aeval_def, ← evaluationP]
  -- Then contract the coefficient ideal to ℤ and reduce modulo l.
  have correctionVanishes := integerPolynomialReducesToZero hl hζ sameOverComplex inside
  apply eq_neg_of_add_eq_zero_left
  simpa only [E, Polynomial.map_add, Polynomial.map_pow, Polynomial.map_sub, Polynomial.map_X]
    using correctionVanishes

end CyclotomicIdealContraction
