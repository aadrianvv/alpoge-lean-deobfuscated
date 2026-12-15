import P.PureShimura.F.FiniteExtensionsOfLaurentSeriesFields

/-!
Project-zilber-pink P.M94728:47–117. Completeness turns the extension
of the parameter ideal into a power of one maximal ideal. A choice of
uniformizer presents the integral closure as a power-series ring.
-/

namespace LaurentSeriesIntegralClosureTeaching

open PowerSeries
open Ideal (span)
open PureShimura2.hCoordBounds.ramanujanIdentities
  (ev isPrecomplete_map_of_finite isPrecomplete_of_pow exists_idempotent_lift)

noncomputable section

variable {B : Type} [CommRing B]

-- project-zilber-pink · P.M94728 · lines 47–65 · w857491 · adapted
/-- A complete nonzero ideal in a Dedekind domain has no second coprime factor. -/
theorem completeIdealIsMaximalPower [IsDedekindDomain B] {J M : Ideal B}
    [IsAdicComplete J B] (idealNonzero : J ≠ ⊥) [M.IsMaximal] :
    ∃ e, 0 < e ∧ J = M ^ e := by
  have insideMaximal : J ≤ M :=
    (IsAdicComplete.le_jacobson_bot J).trans (sInf_le ⟨bot_le, ‹M.IsMaximal›⟩)
  obtain ⟨cofactor, coprime, exponent, factorization⟩ :
      ∃ I, M ⊔ I = ⊤ ∧ ∃ e, J = M ^ e * I :=
    (Ideal.eq_prime_pow_mul_coprime idealNonzero M).imp fun _ h => ⟨h.1, _, h.2⟩
  have exponentPositive : 0 < exponent := by
    refine Nat.pos_of_ne_zero fun zeroExponent => ‹M.IsMaximal›.ne_top ?_
    have cofactorEqualsJ : J = cofactor := by
      simpa only [zeroExponent, pow_zero, one_mul] using factorization
    rw [← coprime, ← cofactorEqualsJ, sup_eq_left.mpr insideMaximal]

  -- Coprimality gives a + b = 1 with a in the power and b in the cofactor.
  obtain ⟨a, aInPower, b, bInCofactor, sumIsOne⟩ :=
    Submodule.mem_sup.mp ((Ideal.eq_top_iff_one _).mp
      (Ideal.pow_sup_eq_top (n := exponent) coprime))
  have bIsComplement : b = 1 - a := by rw [← sumIsOne]; ring
  have approximatelyIdempotent : a * (1 - a) ∈ J := by
    rw [← bIsComplement, factorization]
    exact Ideal.mul_mem_mul aInPower bInCofactor
  obtain ⟨idempotent, sameResidue, idempotentEquation⟩ :=
    exists_idempotent_lift approximatelyIdempotent
  refine ⟨exponent, exponentPositive, ?_⟩
  rcases mul_eq_zero.mp idempotentEquation with isZero | equalsOne
  · have inCofactor : J ≤ cofactor := factorization.le.trans Ideal.mul_le_right
    have negAInCofactor : -a ∈ cofactor := by
      simpa only [isZero, zero_sub] using inCofactor sameResidue
    have aInCofactor : a ∈ cofactor := by
      simpa only [neg_neg] using cofactor.neg_mem negAInCofactor
    have cofactorIsTop : cofactor = ⊤ :=
      (Ideal.eq_top_iff_one _).mpr (sumIsOne ▸ cofactor.add_mem aInCofactor bInCofactor)
    rw [factorization, cofactorIsTop, Ideal.mul_top]
  · have idempotentIsOne : idempotent = 1 := sub_eq_zero.mp equalsOne
    have oneLessAInMaximal : 1 - a ∈ M := by
      simpa only [idempotentIsOne] using insideMaximal sameResidue
    have aInMaximal : a ∈ M := Ideal.pow_le_self exponentPositive.ne' aInPower
    have maximalContainsOne : (1 : B) ∈ M := by
      convert M.add_mem oneLessAInMaximal aInMaximal using 1
      ring
    exact (‹M.IsMaximal›.ne_top ((Ideal.eq_top_iff_one _).mpr maximalContainsOne)).elim

variable {k : Type} [Field k] [IsAlgClosed k]

-- project-zilber-pink · P.M94728 · lines 69–98 · v048702 · adapted
/-- The presentation sends the formal variable to a chosen uniformizer, not to the old parameter. -/
theorem powerSeriesPresentationOfFiniteDedekindExtension [IsDedekindDomain B]
    [Algebra k⟦X⟧ B] [Module.Finite k⟦X⟧ B]
    (baseInjective : Function.Injective (algebraMap k⟦X⟧ B)) :
    ∃ E : k⟦X⟧ ≃+* B, ∀ c, E (C c) = algebraMap _ B (C c) := by
  have baseIntegral : (algebraMap k⟦X⟧ B).IsIntegral := Algebra.IsIntegral.isIntegral
  let parameterIdeal := (span {(X : k⟦X⟧)}).map (algebraMap _ B)
  have parameterIdealProper : parameterIdeal ≠ ⊤ := fun isTop =>
    span_X_isPrime.ne_top ((Ideal.map_eq_top_iff _ baseInjective baseIntegral).mp isTop)
  have parameterIdealNonzero : parameterIdeal ≠ ⊥ := fun isZero =>
    X_ne_zero (Ideal.span_singleton_eq_bot.mp
      ((Ideal.map_eq_bot_iff_of_injective baseInjective).mp isZero))
  have completeAtParameter : IsAdicComplete parameterIdeal B :=
    { toIsHausdorff := .of_isDomain parameterIdeal parameterIdealProper
      toIsPrecomplete := isPrecomplete_map_of_finite _ }

  -- The extended parameter ideal is a power of the maximal ideal.
  obtain ⟨maximal, maximality⟩ := Ideal.exists_maximal B
  obtain ⟨exponent, exponentPositive, parameterIsPower⟩ :=
    completeIdealIsMaximalPower (M := maximal) parameterIdealNonzero
  have completeAtMaximal : IsAdicComplete maximal B :=
    { toIsHausdorff := .of_isDomain maximal maximality.ne_top
      toIsPrecomplete := isPrecomplete_of_pow exponentPositive
        (parameterIsPower ▸ completeAtParameter.toIsPrecomplete) }
  have : IsLocalRing B := isLocalRing_of_isAdicComplete_maximal maximal
  have : IsDiscreteValuationRing B :=
    ((IsDiscreteValuationRing.TFAE B
      (Ring.not_isField_of_ne_of_ne parameterIdealNonzero parameterIdealProper)).out 1 3).mpr
        ‹IsDedekindDomain B›
  obtain ⟨uniformizer, irreducibleUniformizer⟩ := IsDiscreteValuationRing.exists_irreducible B
  obtain rfl : maximal = span {uniformizer} :=
    (IsLocalRing.eq_maximalIdeal maximality).trans irreducibleUniformizer.maximalIdeal_eq

  obtain ⟨evaluate, evaluatesConstant, evaluatesParameter⟩ :=
    ev _ completeAtMaximal ((algebraMap k⟦X⟧ B).comp C)
      (Ideal.mem_span_singleton_self uniformizer)
  have evaluationInjective : Function.Injective evaluate := by
    refine (injective_iff_map_eq_zero evaluate).mpr fun f mapsToZero => ?_
    by_contra fNonzero
    obtain ⟨order, unitPart, unitTimesPower⟩ :=
      IsDiscreteValuationRing.associated_pow_irreducible fNonzero X_irreducible
    apply pow_ne_zero order irreducibleUniformizer.ne_zero
    rw [← evaluatesParameter, ← map_pow, ← unitTimesPower, map_mul, mapsToZero, zero_mul]
  have parameterMapsToUniformizer :
      (span {(X : k⟦X⟧)}).map evaluate = span {uniformizer} := by
    rw [Ideal.map_span, Set.image_singleton, evaluatesParameter]

  -- Modulo the uniformizer, the only residue coefficients are in k.
  have evaluationSurjective : Function.Surjective evaluate := by
    refine surjective_of_mk_map_comp_surjective (I := span {X}) evaluate
      (haus := parameterMapsToUniformizer ▸ completeAtMaximal.toIsHausdorff) ?_
    rw [parameterMapsToUniformizer]
    let residueCoefficient := (Ideal.Quotient.mk (span {uniformizer})).comp
      ((algebraMap k⟦X⟧ B).comp C)
    have reductionFactorsThroughConstantCoeff :
        residueCoefficient.comp constantCoeff =
          (Ideal.Quotient.mk _).comp (algebraMap _ B) := by
      apply RingHom.ext
      intro f
      apply Ideal.Quotient.eq.mpr
      refine Ideal.pow_le_self exponentPositive.ne' (parameterIsPower.le ?_)
      rw [RingHom.comp_apply, ← map_sub]
      exact Ideal.mem_map_of_mem _ (Ideal.mem_span_singleton.mpr (X_dvd_iff.mpr (by simp)))
    have residueIntegral : residueCoefficient.IsIntegral :=
      RingHom.IsIntegral.tower_top constantCoeff residueCoefficient
        (reductionFactorsThroughConstantCoeff ▸ baseIntegral.trans _ _
          (RingHom.isIntegral_of_surjective _ Ideal.Quotient.mk_surjective))
    have residueSurjective :=
      (IsAlgClosed.ringHom_bijective_of_isIntegral residueCoefficient residueIntegral).2
    intro residue
    obtain ⟨c, rfl⟩ := residueSurjective residue
    exact ⟨C c, congrArg (Ideal.Quotient.mk _) (evaluatesConstant c)⟩
  exact ⟨RingEquiv.ofBijective evaluate ⟨evaluationInjective, evaluationSurjective⟩,
    evaluatesConstant⟩

-- project-zilber-pink · P.M94728 · lines 100–117 · w172340 · adapted
theorem finiteSeparableLaurentPresentation (K : Type) [Field K]
    [Algebra (LaurentSeries k) K] [FiniteDimensional (LaurentSeries k) K]
    [Algebra.IsSeparable (LaurentSeries k) K] : ∃ ρ : K ≃+* LaurentSeries k,
      (∀ c, ρ (algebraMap (LaurentSeries k) K (algebraMap k⟦X⟧ _ (C c))) =
        algebraMap k⟦X⟧ _ (C c)) ∧
      ∀ u, ρ u ∈ (algebraMap k⟦X⟧ _).range ↔
        ((algebraMap (LaurentSeries k) K).comp (algebraMap k⟦X⟧ _)).IsIntegralElem u := by
  let _ : Algebra k⟦X⟧ K :=
    ((algebraMap (LaurentSeries k) K).comp (algebraMap k⟦X⟧ _)).toAlgebra
  have : IsScalarTower k⟦X⟧ (LaurentSeries k) K := .of_algebraMap_eq' rfl
  have := integralClosure.isDedekindDomain k⟦X⟧ (LaurentSeries k) K
  have := IsIntegralClosure.finite k⟦X⟧ (LaurentSeries k) K (integralClosure k⟦X⟧ K)
  have := integralClosure.isFractionRing_of_finite_extension (A := k⟦X⟧) (LaurentSeries k) K

  let integralModel := integralClosure k⟦X⟧ K
  have baseInjective : Function.Injective (algebraMap k⟦X⟧ integralModel) :=
    fun a b equalInIntegralModel =>
      IsFractionRing.injective _ (LaurentSeries k)
        ((algebraMap _ K).injective (congrArg Subtype.val equalInIntegralModel))
  obtain ⟨integralIso, fixesConstants⟩ :=
    powerSeriesPresentationOfFiniteDedekindExtension (k := k) (B := integralModel) baseInjective
  let fractionIso : LaurentSeries k ≃+* K := IsFractionRing.ringEquivOfRingEquiv integralIso
  have extendsIntegralIso (f : k⟦X⟧) :
      fractionIso (algebraMap k⟦X⟧ (LaurentSeries k) f) =
        algebraMap integralModel K (integralIso f) :=
    IsFractionRing.ringEquivOfRingEquiv_algebraMap integralIso f
  refine ⟨fractionIso.symm, ?_, ?_⟩
  · intro c
    apply (RingEquiv.symm_apply_eq _).mpr
    rw [extendsIntegralIso, fixesConstants]
    rfl
  · intro u
    constructor
    · rintro ⟨f, comesFromPowerSeries⟩
      have evaluatesToU : algebraMap integralModel K (integralIso f) = u := by
        rw [← extendsIntegralIso, comesFromPowerSeries, fractionIso.apply_symm_apply]
      exact evaluatesToU ▸ (integralIso f).2
    · intro integral
      let integralValue : integralModel := ⟨u, integral⟩
      refine ⟨integralIso.symm integralValue, ?_⟩
      apply (RingEquiv.eq_symm_apply _).mpr
      rw [extendsIntegralIso, integralIso.apply_symm_apply]
      rfl

end
end LaurentSeriesIntegralClosureTeaching
