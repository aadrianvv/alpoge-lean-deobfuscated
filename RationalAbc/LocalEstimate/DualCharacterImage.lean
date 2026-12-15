import RationalAbc.LocalEstimate.ReversedEvaluation

/-!
# The annihilator formula for arbitrary slot degree tests

Project 11, P.M93783. Reading of Alpöge–Anonymous–Claude.
For N ≤ p, a derivative with slot degree at least p raised to the
slot depth has weight at least p and vanishes on the strict truncation.
This gives the tail vanishing needed for reversed evaluation.

Apply the resulting operator and take the constant term. For every
predicate on slot degrees the image of its reversed support is exactly
the annihilator of the complementary ordinary support. Multiplication by
the integer character polynomial acts by the dual of translation.
-/

noncomputable section

namespace RationalAbcReading.LocalGeometry

namespace LinearSystems.Coordinates.WittCoordinates.DualConstruction
open MvPolynomial

variable {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ} {K : Type} [Field K] {N : ℝ}

theorem derivative_zero_above_cutoff {I : WittMultiIndex dep} (hI : N ≤ indexWeight p 1 I) (Q : truncatedSpace p dep K N) : D p K I Q = 0 := by
  rw [← support_eq_empty, Finset.eq_empty_iff_forall_notMem]
  intro a ha
  obtain ⟨b, hb, hab⟩ := support_D ha
  have h1 : indexWeight p 1 b = indexWeight p 1 (a + I) := by rw [indexWeight_eq_degreeWeight, indexWeight_eq_degreeWeight, hab, slotDegree_add]
  have h2 := mem_weightBelow_iff.1 Q.2 b hb
  have h3 := indexWeight_nonneg (p := p) (ω := 1) (fun _ => zero_le_one) a
  rw [indexWeight_add] at h1
  linarith

theorem prime_le_indexWeight {I : WittMultiIndex dep} {l : ι} (h : p ^ dep l ≤ slotDegree p I l) : (p : ℝ) ≤ indexWeight p 1 I := by
  have hp : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
  rw [indexWeight_eq_sum]
  refine le_trans ?_ (Finset.single_le_sum (fun l _ => by simp only [Pi.one_apply]; positivity) (Finset.mem_univ l))
  have h' : (p : ℝ) ^ dep l ≤ slotDegree p I l := by exact_mod_cast h
  rw [Pi.one_apply, one_mul, le_div_iff₀ (pow_pos hp _), mul_comm]
  exact mul_le_mul_of_nonneg_right h' hp.le

section image
variable {A : Type} [CommRing A] [Algebra K A] {T : CoordPolynomial A dep} {ν : ι → ℕ → A}

theorem image_eq_annihilator (h : MultiplicativePolynomial p T) (hν : ∀ l i, ν l i ∈ coefficientDegreeSpan p K T (Pi.single l (p ^ i)))
    (hT : GradedImage p K ν T) (ε : A →ₗ[K] TruncatedDual p dep K N) (hε : ∀ I, ε (T.coeff I) = coeffFunctional p K N I) (S : (ι → ℕ) → Prop) :
    (restrictSupport K {a : WittMultiIndex dep | S (reversedDegree p a)}).map (ε.comp (evalReversed dep K ν).toLinearMap) =
      truncatedAnnihilator p dep K N (restrictSupport K {a : WittMultiIndex dep | ¬ S (slotDegree p a)}) := by
  rw [annihilator_restrictSupport]
  apply le_antisymm
  · rw [restrictSupport_eq_span, Submodule.map_span, Submodule.span_le]
    rintro _ ⟨_, ⟨a, ha, rfl⟩, rfl⟩
    refine (Submodule.map_span_le ε _ _).2 ?_ ⟨_, evalReversed_monomial_mem h hν a, rfl⟩
    rintro _ ⟨I, hI, rfl⟩
    rw [hε]
    exact Submodule.subset_span ⟨I, fun h => h (hI ▸ ha), rfl⟩
  · rw [Submodule.span_le]
    rintro _ ⟨I, hI, rfl⟩
    obtain ⟨φ, hφ, hImage⟩ := hT I
    refine ⟨φ, restrictSupport_mono K (fun a ha => ?_) hφ, ?_⟩
    · rw [Set.mem_ofPred_eq, show reversedDegree p a = slotDegree p I from ha]
      exact not_not.1 hI
    · rw [LinearMap.comp_apply, hImage, hε]
end image

variable (p K N) in
def constantTermAfter : Module.End K (truncatedSpace p dep K N) →ₗ[K] TruncatedDual p dep K N := LinearMap.llcomp K _ _ _ (coeffFunctional p K N 0)

omit [Fact p.Prime] [Fintype ι] [DecidableEq ι] in
theorem constantTermAfter_mul (u u' : Module.End K (truncatedSpace p dep K N)) :
    constantTermAfter p K N (u * u') = u'.dualMap (constantTermAfter p K N u) := rfl

theorem exists_dualityMap [CharP K p] [Infinite K] {c : ℕ → ℕ} (hc : CharacterCoefficients p c) (hN : N ≤ p) :
    ∃ π : CoordPolynomial K dep →ₗ[K] TruncatedDual p dep K N,
      (∀ S : (ι → ℕ) → Prop, (restrictSupport K {a : WittMultiIndex dep | S (reversedDegree p a)}).map π =
        truncatedAnnihilator p dep K N (restrictSupport K {a : WittMultiIndex dep | ¬ S (slotDegree p a)})) ∧
      ∀ (z : ι → ℤ) (B M : Submodule K (CoordPolynomial K dep)), B.map π = truncatedAnnihilator p dep K N M →
        (B.map (LinearMap.mulLeft K (integerCharacterPolynomial p dep c K z))).map π =
          truncatedAnnihilator p dep K N (M.comap (translateWitt dep K (integerWittPoint p K z)).toLinearMap) := by
  obtain ⟨t, ht, hDerivative, hTranslate⟩ := exists_strict_representation (p := p) (dep := dep) (K := K) N
  obtain ⟨A, _, _, f, T, hf, hT, hCoeff, hEvaluate⟩ := ht.exists_multiplicative_polynomial
  have hp : (p : A) = 0 := by rw [← map_natCast (algebraMap K A), CharP.cast_eq_zero, map_zero]
  have hp1 : 1 ≤ p := (Fact.out : p.Prime).pos
  have hLargeDegree : ∀ I l i, dep l ≤ i → p ^ i ≤ slotDegree p I l → T.coeff I = 0 := fun I l i hi h => by
    apply hf
    rw [hCoeff, map_zero]
    refine LinearMap.ext fun Q => Subtype.ext ?_
    rw [hDerivative]
    exact derivative_zero_above_cutoff (hN.trans (prime_le_indexWeight ((Nat.pow_le_pow_right hp1 hi).trans h))) Q
  have hM : ∀ l, dep l ≤ Finset.univ.sup dep := fun l => Finset.le_sup (Finset.mem_univ l)
  obtain ⟨ν, hν, -, hProduct⟩ := hT.exists_factorization hc K (Finset.univ.sup dep) fun I l => hLargeDegree I l _ (hM l)
  have hTailZero : ∀ l i, dep l ≤ i → ν l i = 0 := fun l i hi => by
    refine (Submodule.span_eq_bot.2 ?_).le (hν l i)
    rintro _ ⟨I, hI, rfl⟩
    exact hLargeDegree I l i hi (by rw [hI, Pi.single_eq_same])
  have hgr : GradedImage p K ν T := hProduct ▸ gradedImage_product hp hTailZero _
  have hε : ∀ I, ((constantTermAfter p K N).comp f.toLinearMap) (T.coeff I) = coeffFunctional p K N I := fun I => by
    refine LinearMap.ext fun Q => ?_
    rw [LinearMap.comp_apply, AlgHom.toLinearMap_apply, hCoeff, coeffFunctional_apply, ← constantCoeff_D (p := p), ← hDerivative]
    rfl
  refine ⟨_, image_eq_annihilator hT hν hgr _ hε, fun z B M hB => ?_⟩
  have he : f (evalReversed dep K ν (integerCharacterPolynomial p dep c K z)) = operatorValue (p := p) (K := K) (dep := dep) (E := Module.End K (truncatedSpace p dep K N)) t (integerWittPoint p K z) := by
    rw [evalReversed_int hc.zero hTailZero hM, ← hProduct, ← hEvaluate, CoordinateFamily.map_integerWittPoint]
  have hinv : ∀ y y' : CoordinateFamily p ι K, y + y' = 0 → ∀ Q, operatorValue (p := p) (K := K) (dep := dep) (E := Module.End K (truncatedSpace p dep K N)) t y (operatorValue (p := p) (K := K) (dep := dep) (E := Module.End K (truncatedSpace p dep K N)) t y' Q) = Q := fun y y' h Q => by
    apply Subtype.ext
    rw [hTranslate, hTranslate, ← translate_add, h, translate_zero, AlgHom.id_apply]
  rw [← map_annihilator (hTranslate (integerWittPoint p K z)) (hinv _ _ (add_neg_cancel _)) (hinv _ _ (neg_add_cancel _)), ← hB,
    ← Submodule.map_comp, ← Submodule.map_comp]
  congr 1
  refine LinearMap.ext fun φ => ?_
  simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, LinearMap.mulLeft_apply]
  rw [mul_comm, map_mul, map_mul, he, constantTermAfter_mul]

end LinearSystems.Coordinates.WittCoordinates.DualConstruction

end RationalAbcReading.LocalGeometry
