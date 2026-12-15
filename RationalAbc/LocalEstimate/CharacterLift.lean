import RationalAbc.LocalEstimate.CommutingCoefficients

/-!
# Building the four fields of the operator lift

Project 11, P.M61223. Reading of Alpöge–Anonymous–Claude.
Pull degree spans back along the embedding into the operator algebra.
A cutoff on the coefficients forces all sufficiently high spans to
vanish. Factorization now supplies the nilpotent parameters.

Evaluate at the reversed factors and apply the embedding. The leading term
estimate for monomials gives the strictly increasing moment condition.
At integer points use the product of the prefix inverses as correction.
At a point supported in one coordinate only that prefix remains, and
the tail is a polynomial with constant term one.
-/

noncomputable section

namespace RationalAbcReading.LocalGeometry

namespace LinearSystems.Coordinates.WittCoordinates.WeightSums
open MvPolynomial

variable {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ} {c : ℕ → ℕ}
  {K A E : Type} [Field K] [Infinite K] [CommRing A] [Algebra K A] [Ring E] [Algebra K E]

def operatorDegreeSpaces {t : WittMultiIndex dep →₀ E} (ht : OperatorRepresentation p K t) (f : A →ₐ[K] E) : DegreeSpaces K A (ι → ℕ) where
  G S := (operatorDegreeSpan p K t S).comap f.toLinearMap
  mono h := Submodule.comap_mono (Submodule.span_mono fun _ ⟨I, hI, e⟩ => ⟨I, h _ hI, e⟩)
  one h := Submodule.subset_span ⟨0, by rwa [slotDegree_zero], by simp [ht.zero]⟩
  mul h x y hx hy := by simpa using ht.mul_mem_operatorDegreeSpan h hx hy

theorem mem_operatorDegreeSpaces {t : WittMultiIndex dep →₀ E} (ht : OperatorRepresentation p K t) {f : A →ₐ[K] E} {S : (ι → ℕ) → Prop} {x : A} :
    x ∈ (operatorDegreeSpaces ht f).G S ↔ f x ∈ operatorDegreeSpan p K t S := Iff.rfl

variable [CharP K p] {D : ℕ} {t : WittMultiIndex (coordinateDepth dep) →₀ E} {f : A →ₐ[K] E}

theorem exists_nilpotentParameters (hc : CharacterCoefficients p c) (ht : OperatorRepresentation p K t)
    (hCutoff : ∀ I (β : Coordinate dep), p ^ (D + β.1.2 + 1) ≤ slotDegree p I β → t I = 0) (hf : Function.Injective f)
    {T : CoordPolynomial A (coordinateDepth dep)} (hT : MultiplicativePolynomial p T) (hcoeff : ∀ I, f (T.coeff I) = t I)
    (hEvaluate : ∀ y : CoordinateFamily p (Coordinate dep) K, f (ev A (coordinateDepth dep) (CoordinateFamily.map (algebraMap K A) y) T) = operatorValue t y) :
    ∃ n M, NilpotentParameters p (operatorDegreeSpaces ht f) D n ∧ (∀ β : Coordinate dep, D + β.1.2 + 1 ≤ M) ∧ ∀ z : Coordinate dep → ℤ, operatorValue t (integerWittPoint p K z) =
      f (∏ β, ∏ i ∈ Finset.range M, wittCharacter c (β.1.2 + 1) (z β : WittVector p A) (n β i)) := by
  obtain ⟨M, hM⟩ := Finite.exists_le fun β : Coordinate dep => D + β.1.2 + 1
  obtain ⟨n, h1, h2, h3⟩ := hT.exists_factorization hc K M fun I β hI => hf (by
    rw [hcoeff, map_zero, hCutoff I β ((Nat.pow_le_pow_right (Fact.out : p.Prime).pos (hM β)).trans hI)])
  refine ⟨n, M, ⟨fun β i => ?_, h2, fun β x hx => hf ?_⟩, hM, fun z => ?_⟩
  · refine (Submodule.span_le.2 ?_ : coefficientDegreeSpan p K T _ ≤ _) (h1 β i)
    rintro _ ⟨I, hI, rfl⟩
    exact (mem_operatorDegreeSpaces ht).2 (Submodule.subset_span ⟨I, hI, hcoeff I⟩)
  · have hb : operatorDegreeSpan p K t (fun w => p ^ (D + β.1.2 + 1) ≤ w β) ≤ ⊥ := by
      refine Submodule.span_le.2 ?_
      rintro _ ⟨I, hI, rfl⟩
      exact hCutoff I β hI
    rw [map_zero]
    exact hb ((mem_operatorDegreeSpaces ht).1 hx)
  · rw [← hEvaluate, CoordinateFamily.map_integerWittPoint, h3, map_prod (ev A _ _)]
    refine congrArg f (Finset.prod_congr rfl fun β _ => ?_)
    rw [map_prod]
    exact Finset.prod_congr rfl fun i _ => ev_int_characterFactor (prime_zero_of_charP K) z β i _

omit [CharP K p] in
theorem map_mem_scaledDegreeSpan {ht : OperatorRepresentation p K t} {S : WittMultiIndex dep → Prop} {x : A}
    (hx : x ∈ ((operatorDegreeSpaces ht f).comap (scaleDegrees p D)).G S) : f x ∈ ⨆ s ∈ {s | S s}, scaledDegreeSpan p K D t s := by
  refine (Submodule.span_le.2 ?_ : operatorDegreeSpan p K t _ ≤ _) ((mem_operatorDegreeSpaces ht).1 hx)
  rintro _ ⟨I, ⟨s, hs, hI⟩, rfl⟩
  exact le_iSup₂_of_le (f := fun s (_ : s ∈ {s | S s}) => scaledDegreeSpan p K D t s) s hs le_rfl
    (Submodule.subset_span ⟨I, congrFun hI, rfl⟩)

theorem lift_of_reversedFactors (hc : CharacterCoefficients p c) {ht : OperatorRepresentation p K t} {n : Coordinate dep → ℕ → A} (h : NilpotentParameters p (operatorDegreeSpaces ht f) D n) {M' : ℕ}
    {ν : ι → ℕ → A} (g : ReversedFactors p c (operatorDegreeSpaces ht f) D n M' ν) {M : ℕ} (hM : ∀ β : Coordinate dep, D + β.1.2 + 1 ≤ M)
    (hEvaluate : ∀ z : Coordinate dep → ℤ, operatorValue t (integerWittPoint p K z) =
      f (∏ β, ∏ i ∈ Finset.range M, wittCharacter c (β.1.2 + 1) (z β : WittVector p A) (n β i))) :
    OperatorLift p K D t (integerCharacterPolynomial p dep c K) (f.comp (aeval fun β : Coordinate dep => ν β.1.1 (dep β.1.1 - 1 - β.1.2)))
      fun β => f (n β D) where
  generator_mem β := by
    refine (mem_operatorDegreeSpaces ht).1 ((operatorDegreeSpaces ht f).mono ?_ (h.mem_scaledDegree β 0))
    rintro _ ⟨_, rfl, rfl⟩ γ
    rfl
  lead a L hL hL' := by
    have e : (L.map fun β => f (n β D) ^ a β).prod = f (∏ β, n β D ^ a β) := by
      rw [← Finset.eq_univ_of_forall (s := L.toFinset) fun β => List.mem_toFinset.2 (hL' β),
        List.prod_toFinset _ hL, map_list_prod, List.map_map]
      simp [Function.comp_def]
    rw [e, AlgHom.comp_apply, aeval_monomial, map_one, one_mul, Finsupp.prod_fintype _ _ (by simp), ← map_sub]
    exact map_mem_scaledDegreeSpan (g.lead h hc a)
  point z := by
    have hR : AdditiveRelation fun u w : Coordinate dep → ℕ => ∀ β, w β ≤ u β :=
      ⟨fun _ => le_rfl, fun _ _ _ _ h h' β => add_le_add (h β) (h' β)⟩
    refine ⟨f (∏ β, prefixInverse p c D n β (z β.1.1)), (mem_operatorDegreeSpaces ht).1 ?_, ?_⟩
    · have := (operatorDegreeSpaces ht f).prod_mem hR Finset.univ (a := fun β => Pi.single β (2 * p ^ (D + β.1.2)))
        (x := fun β => prefixInverse p c D n β (z β.1.1)) fun β _ => (operatorDegreeSpaces ht f).mono (fun w hw γ => by
          by_cases e : γ = β
          · simpa [e] using hw.1
          · simp [hw.2 γ e]) (h.prefixInverse_mem hc β _)
      rwa [Finset.univ_sum_single fun β : Coordinate dep => 2 * p ^ (D + β.1.2)] at this
    · have e : aeval (fun β : Coordinate dep => ν β.1.1 (dep β.1.1 - 1 - β.1.2)) (integerCharacterPolynomial p dep c K z) =
          ∏ β : Coordinate dep, wittCharacter c (dep β.1.1) (z β.1.1 : WittVector p A) (ν β.1.1 (dep β.1.1 - 1 - β.1.2)) := by
        rw [integerCharacterPolynomial, map_prod]
        refine Finset.prod_congr rfl fun β _ => ?_
        rw [← RingHom.coe_coe, map_wittCharacter, integerWittPoint, map_intCast, RingHom.coe_coe, aeval_X]
      rw [hEvaluate, ← map_mul, ← Finset.prod_mul_distrib, AlgHom.comp_apply, e, ← map_sub,
        Finset.prod_congr rfl fun β _ => h.cancel_prefix hc β (z β.1.1) (hM β)]
      exact (mem_operatorDegreeSpaces ht).1 (g.point_sub_mem h hc z)
  top β := by
    obtain ⟨q, hq, hq'⟩ := h.top_character_polynomial hc β
    refine ⟨f (prefixInverse p c D n β ((p : ℤ) ^ β.1.2)), (mem_operatorDegreeSpaces ht).1 (h.prefixInverse_mem hc β _), q, hq, ?_⟩
    rw [hEvaluate, Finset.prod_eq_single β, ← map_mul, Pi.single_eq_same, h.cancel_prefix hc β _ (hM β), hq',
      ← map_pow, Polynomial.aeval_algHom_apply]
    · intro γ _ hγ
      rw [Pi.single_eq_of_ne hγ, Int.cast_zero]
      exact Finset.prod_eq_one fun i _ => wittCharacter_zero_left hc.zero _ _
    · exact fun hβ => absurd (Finset.mem_univ β) hβ

end LinearSystems.Coordinates.WittCoordinates.WeightSums

end RationalAbcReading.LocalGeometry
