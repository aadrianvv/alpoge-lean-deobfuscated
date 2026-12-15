import P.Arithmetic.B.BinaryEliminationAndFiniteIntersections
import P.Arithmetic.P.PolynomialParametrizationIdentities
import Notes.PolynomialFieldGenerator.Reparametrize
import Notes.CofiniteIntegralParametrization.Denominator

/-!
The rational inverse is initially an identity along the parametrization.
Homogenize and divide by the irreducible curve equation to transport it
to every curve point where its denominator is nonzero. A single scale
then makes the recovered parameters of integer points integral.
-/

set_option autoImplicit false

noncomputable section

open ArithmeticCore.Deduction2.BinaryValues2
open ArithmeticCore.Deduction2.BinaryValues2.RationalCurveParam.PolynomialParametrization2
open scoped Polynomial

namespace CofiniteIntegralParametrization

/-- A cleared coordinate identity along the new parametrization holds modulo G. -/
private theorem coordinateIdentityModuloCurve {G A B : BinaryPolynomial2} {p q : ℚ[X]}
    (curveIrreducible : Irreducible G) (nonconstant : 0 < p.natDegree ∨ 0 < q.natDegree)
    (curveIdentity : MvPolynomial.aeval ![p, q] G = 0)
    (inverseIdentity : MvPolynomial.aeval ![p, q] A = Polynomial.X * MvPolynomial.aeval ![p, q] B)
    (j : Fin 2) :
    G ∣ homogenizeAt5 (![p, q] j) A B - MvPolynomial.X j * B ^ (![p, q] j).natDegree := by
  apply dvd_of_common_parametrization curveIrreducible nonconstant curveIdentity
  rw [map_sub, map_homogenize_at_of_eq_mul _ _ A B Polynomial.X inverseIdentity,
    map_mul, map_pow, MvPolynomial.aeval_X, Polynomial.aeval_X_left_apply]
  ring

/-- Off the zero set of B, the cleared identity recovers the actual coordinate. -/
private theorem coordinateAtOpenPoint {G A B : BinaryPolynomial2} (x : Fin 2 → ℚ)
    (w : ℚ[X]) (j : Fin 2)
    (onCurve : MvPolynomial.aeval x G = 0)
    (denominatorNonzero : MvPolynomial.aeval x B ≠ 0)
    (coordinateIdentity : G ∣ homogenizeAt5 w A B - MvPolynomial.X j * B ^ w.natDegree) :
    w.eval (MvPolynomial.aeval x A / MvPolynomial.aeval x B) = x j := by
  let value : BinaryPolynomial2 →ₐ[ℚ] ℚ := MvPolynomial.aeval x
  let τ := value A / value B
  change w.eval τ = x j
  have numeratorAsProduct : value A = τ * value B := (div_mul_cancel₀ _ denominatorNonzero).symm
  obtain ⟨factor, identity⟩ := coordinateIdentity
  have clearedZero : value (homogenizeAt5 w A B - MvPolynomial.X j * B ^ w.natDegree) = 0 := by
    rw [identity, map_mul, show value G = 0 from onCurve, zero_mul]
  have coordinateValue : value (MvPolynomial.X j) = x j := MvPolynomial.aeval_X _ _
  rw [map_sub, map_homogenize_at_of_eq_mul value w A B τ numeratorAsProduct,
    map_mul, map_pow, coordinateValue, Polynomial.coe_aeval_eq_eval] at clearedZero
  have factored : value B ^ w.natDegree * (w.eval τ - x j) = 0 := by
    rw [mul_sub, mul_comm (value B ^ w.natDegree) (x j)]
    exact clearedZero
  exact sub_eq_zero.mp ((mul_eq_zero.mp factored).resolve_left (pow_ne_zero _ denominatorNonzero))

-- Project 07 · P.M18849 · lines 17–77 · adapted

/-- All but finitely many integer points on the curve have integer parameters after rescaling. -/
theorem cofiniteIntegralParametrization (G : BinaryPolynomial2) (p q : ℚ[X])
    (curveIrreducible : Irreducible G) (nonconstant : 0 < p.natDegree ∨ 0 < q.natDegree)
    (curveIdentity : MvPolynomial.aeval ![p, q] G = 0) :
    ∃ (p₀ q₀ : ℚ[X]) (E : Finset (ℤ × ℤ)), ∀ z : ℤ × ℤ, val G z = 0 → z ∉ E →
      ∃ t : ℤ, (p₀.eval (t : ℚ), q₀.eval (t : ℚ)) = ((z.1 : ℚ), (z.2 : ℚ)) := by
  classical
  obtain ⟨c, p₁, q₁, A, B, cNonconstant, rfl, rfl, inverseDenominatorNonzero, inverseIdentity⟩ :=
    PolynomialFieldGenerator.existsCommonRightFactorWithInverse nonconstant
  have newCurveIdentity : MvPolynomial.aeval ![p₁, q₁] G = 0 := by
    apply eq_zero_of_comp_eq_zero cNonconstant
    rw [← aeval_comp_pair_eq_comp_aeval]
    exact curveIdentity
  have newPairNonconstant : 0 < p₁.natDegree ∨ 0 < q₁.natDegree := by
    rcases nonconstant with pPositive | qPositive
    · left
      rw [Polynomial.natDegree_comp] at pPositive
      exact Nat.pos_of_ne_zero fun h => by simp [h] at pPositive
    · right
      rw [Polynomial.natDegree_comp] at qPositive
      exact Nat.pos_of_ne_zero fun h => by simp [h] at qPositive
  have denominatorSharesNoCurveFactor : ¬ G ∣ B := by
    rintro ⟨factor, rfl⟩
    exact inverseDenominatorNonzero (by rw [map_mul, newCurveIdentity, zero_mul])
  let exceptional := finite_common_integer_zeros curveIrreducible denominatorSharesNoCurveFactor
  have identities := coordinateIdentityModuloCurve curveIrreducible newPairNonconstant
    newCurveIdentity inverseIdentity
  obtain ⟨i, positiveCoordinate⟩ : ∃ i : Fin 2, 0 < (![p₁, q₁] i).natDegree := by
    rcases newPairNonconstant with hp | hq
    · exact ⟨0, hp⟩
    · exact ⟨1, hq⟩
  -- A single choice of a works for every nonexceptional integer point.
  obtain ⟨a, aNonzero, clearsInput⟩ :=
    IntegralValueDenominators.existsUniformDenominator (![p₁, q₁] i) positiveCoordinate
  refine ⟨p₁.comp (Polynomial.C a⁻¹ * Polynomial.X), q₁.comp (Polynomial.C a⁻¹ * Polynomial.X),
    exceptional.toFinset, ?_⟩
  intro z onCurve outside
  let x : Fin 2 → ℚ := ![(z.1 : ℚ), (z.2 : ℚ)]
  have denominatorNonzero : MvPolynomial.aeval x B ≠ 0 :=
    fun h => outside ((Set.Finite.mem_toFinset exceptional).mpr ⟨onCurve, h⟩)
  let τ := MvPolynomial.aeval x A / MvPolynomial.aeval x B
  have recover (j : Fin 2) : (![p₁, q₁] j).eval τ = x j :=
    coordinateAtOpenPoint x _ j onCurve denominatorNonzero (identities j)
  have coordinateIsInteger : (![p₁, q₁] i).eval τ = ((![z.1, z.2] i : ℤ) : ℚ) := by
    rw [recover i]
    fin_cases i <;> rfl
  obtain ⟨t, integralParameter⟩ := clearsInput τ _ coordinateIsInteger
  have scaleBack : a⁻¹ * (t : ℚ) = τ := by
    rw [integralParameter, ← mul_assoc, inv_mul_cancel₀ aNonzero, one_mul]
  refine ⟨t, ?_⟩
  simp only [Polynomial.eval_comp, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, scaleBack]
  exact Prod.ext (recover 0) (recover 1)

end CofiniteIntegralParametrization
