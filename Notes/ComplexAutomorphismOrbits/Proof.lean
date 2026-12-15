module

public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.RingTheory.AlgebraicIndependent.Adjoin
public import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
public import Mathlib.RingTheory.AlgebraicIndependent.Transcendental

@[expose] public section

/-!
Project 04, P.M77491:24–87 (adapted). Transport polynomial substitutions
through the fraction field of algebraically independent parameters.
For a transcendental z, the substitutions T ↦ T + n give all the
distinct images z + n under complex automorphisms fixing the base.
-/

namespace ComplexAutomorphismOrbitsTeaching

open IntermediateField

-- Project 04 · P.M77491 · lines 10–13 · adapted
private theorem extendOverAlgebraicBase {K : Type} [Field K] [Algebra K ℂ] [Algebra.IsAlgebraic K ℂ]
    (action : K ≃+* K) :
    ∃ σ : ℂ ≃+* ℂ, ∀ x : K, σ (algebraMap K ℂ x) = algebraMap K ℂ (action x) := by
  have : IsAlgClosure K ℂ := IsAlgClosure.mk Complex.isAlgClosed inferInstance
  exact ⟨IsAlgClosure.equivOfEquiv ℂ ℂ action,
    IsAlgClosure.equivOfEquiv_algebraMap ℂ ℂ action⟩

-- Project 04 · P.M77491 · lines 15–22, 31–36, 73–77 · adapted
/-- Once an automorphism of the generated field extends to ℂ, its action on
    all polynomial values is the chosen substitution before evaluation. -/
private theorem extendPolynomialAction (E : Subfield ℂ) {ι : Type} {x : ι → ℂ}
    (independent : AlgebraicIndependent E x) (substitution : MvPolynomial ι E ≃+* MvPolynomial ι E)
    (extendAdjoin : ∀ action : adjoin E (Set.range x) ≃+* adjoin E (Set.range x),
      ∃ σ : ℂ ≃+* ℂ, ∀ y : adjoin E (Set.range x), σ y = action y) :
    ∃ σ : ℂ ≃+* ℂ, ∀ P : MvPolynomial ι E,
      σ (MvPolynomial.aeval x P) = MvPolynomial.aeval x (substitution P) := by
  let chart := independent.aevalEquivField
  let fractionAction : FractionRing (MvPolynomial ι E) ≃+* FractionRing (MvPolynomial ι E) :=
    IsFractionRing.ringEquivOfRingEquiv substitution
  let action := chart.symm.toRingEquiv.trans (fractionAction.trans chart.toRingEquiv)
  obtain ⟨σ, agreesOnAdjoin⟩ := extendAdjoin action
  refine ⟨σ, fun P => ?_⟩
  let intoFractionField := algebraMap (MvPolynomial ι E) (FractionRing (MvPolynomial ι E))
  calc
    σ (MvPolynomial.aeval x P) = σ (chart (intoFractionField P)) := by
      rw [independent.aevalEquivField_algebraMap_apply_coe P]
    _ = action (chart (intoFractionField P)) := agreesOnAdjoin _
    _ = MvPolynomial.aeval x (substitution P) := by
      simp [action, fractionAction, chart, intoFractionField,
        independent.aevalEquivField_algebraMap_apply_coe]

-- Project 04 · P.M77491 · lines 24–36 · w039781 · adapted
theorem subfieldAutomorphismExtends (E : Subfield ℂ) (action : E ≃+* E) :
    ∃ σ : ℂ ≃+* ℂ, ∀ x : E, σ x = action x := by
  obtain ⟨basis, isBasis⟩ := exists_isTranscendenceBasis E ℂ
  have := isBasis.isAlgebraic_field
  obtain ⟨σ, polynomialAction⟩ :=
    extendPolynomialAction E isBasis.1 (MvPolynomial.mapEquiv basis action) fun t => by
      obtain ⟨σ, agrees⟩ := extendOverAlgebraicBase t
      exact ⟨σ, agrees⟩
  refine ⟨σ, fun a => ?_⟩
  -- Apply the polynomial formula only to constants; the basis is unchanged.
  simpa [Subfield.algebraMap_ofSubfield] using polynomialAction (MvPolynomial.C a)

-- Project 04 · P.M77491 · lines 38–46 · w564603 · adapted
theorem embeddedAlgebraicClosureAutomorphismExtends {F : Type} [Field F]
    (embedding : AlgebraicClosure F →+* ℂ) (action : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) :
    ∃ σ : ℂ ≃+* ℂ, ∀ x, σ (embedding x) = embedding (action x) := by
  let intoImage := embedding.rangeRestrictFieldEquiv
  let actionOnImage := intoImage.symm.trans (action.toRingEquiv.trans intoImage)
  obtain ⟨σ, agreesOnImage⟩ := subfieldAutomorphismExtends embedding.fieldRange actionOnImage
  refine ⟨σ, fun x => ?_⟩
  simpa [actionOnImage, intoImage, RingHom.rangeRestrictFieldEquiv_apply_coe] using
    agreesOnImage (intoImage x)

-- Project 04 · P.M77491 · lines 48–56 · adapted
private theorem transcendentalOutsideEmbeddedClosure {F : Type} [Field F]
    (embedding : AlgebraicClosure F →+* ℂ) (z : ℂ) (outside : z ∉ Set.range embedding) :
    Transcendental embedding.fieldRange z := by
  have : IsAlgClosed embedding.fieldRange :=
    IsAlgClosed.of_ringEquiv _ _ embedding.rangeRestrictFieldEquiv
  intro algebraic
  have degreeOne : (minpoly embedding.fieldRange z).degree = 1 :=
    IsAlgClosed.degree_eq_one_of_irreducible _ (minpoly.irreducible algebraic.isIntegral)
  obtain ⟨a, aMapsToZ⟩ := minpoly.mem_range_of_degree_eq_one embedding.fieldRange z degreeOne
  obtain ⟨aOriginal, aRepresents⟩ := a.property
  exact outside ⟨aOriginal, aRepresents.trans aMapsToZ⟩

-- Project 04 · P.M77491 · lines 67–70 · adapted
private noncomputable def translateVariable (E : Subfield ℂ) (n : ℕ) :
    MvPolynomial Unit E ≃ₐ[E] MvPolynomial Unit E :=
  AlgEquiv.ofAlgHom (MvPolynomial.aeval fun _ => MvPolynomial.X () + MvPolynomial.C (n : E))
    (MvPolynomial.aeval fun _ => MvPolynomial.X () - MvPolynomial.C (n : E))
    (by ext; simp) (by ext; simp)

-- Project 04 · P.M77491 · lines 58–87 · w310009 · adapted
theorem finiteOrbitLiesInEmbeddedAlgebraicClosure {F : Type} [Field F]
    (embedding : AlgebraicClosure F →+* ℂ) (z : ℂ)
    (S : Set ℂ) (finiteS : S.Finite)
    (containsOrbit : ∀ σ : ℂ ≃+* ℂ, (∀ x, σ (embedding x) = embedding x) → σ z ∈ S) :
    z ∈ Set.range embedding := by
  by_contra outside
  let E := embedding.fieldRange
  have independent : AlgebraicIndependent E (fun _ : Unit => z) :=
    algebraicIndependent_unique_type_iff.mpr (transcendentalOutsideEmbeddedClosure embedding z outside)
  have everyTranslate (n : ℕ) : z + n ∈ S := by
    obtain ⟨σ, polynomialAction⟩ :=
      extendPolynomialAction E independent (translateVariable E n).toRingEquiv fun action =>
        subfieldAutomorphismExtends _ action
    have fixesConstants (a : AlgebraicClosure F) : σ (embedding a) = embedding a := by
      simpa [translateVariable, Subfield.algebraMap_ofSubfield] using
        polynomialAction (MvPolynomial.C (embedding.rangeRestrictFieldEquiv a))
    have movesZ : σ z = z + n := by
      simpa [translateVariable] using polynomialAction (MvPolynomial.X ())
    exact movesZ ▸ containsOrbit σ fixesConstants
  -- The natural translations are pairwise distinct in ℂ.
  exact Set.infinite_of_injective_forall_mem
    (fun a b same => by exact_mod_cast add_left_cancel same) everyTranslate finiteS

end ComplexAutomorphismOrbitsTeaching
