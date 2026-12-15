module

public import P.Zeta.A.ArtinLogSeriesData

@[expose] public section

/-!
# An inertia-coset proof of the Frobenius average

At a fixed prime, the elements acting as the same residue-field power
form a left inertia orbit. Summing a character on that orbit gives the
constant Hecke value in the trivial case and cancels in the other case.
-/

namespace InertiaFrobeniusAverageTeaching

open NumberField IsDedekindDomain ZetaTheory
open scoped Classical

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]

section InertiaPairs

variable [IsGalois K L]

-- project-zeros · P.M56586 · lines 17–27 · adapted
/-- Iterating a Frobenius lift raises the power on the residue ring to the same exponent. -/
theorem frobeniusPowerOnResidue {Q : Ideal (𝓞 L)} {σ : Gal(L/K)}
    (lift : IsArithFrobAt (𝓞 K) σ Q) (j : ℕ) (y : 𝓞 L) :
    σ ^ j • y - y ^ (Nat.card (𝓞 K ⧸ Q.under (𝓞 K)) ^ j) ∈ Q := by
  rw [← Ideal.Quotient.eq]
  let q := Nat.card (𝓞 K ⧸ Q.under (𝓞 K))
  change Ideal.Quotient.mk Q (σ ^ j • y) = Ideal.Quotient.mk Q (y ^ (q ^ j))
  induction j with
  | zero => simp
  | succ j ih =>
    calc
      Ideal.Quotient.mk Q (σ ^ (j + 1) • y)
          = Ideal.Quotient.mk Q ((σ ^ j • y) ^ q) := by
            rw [pow_succ', mul_smul]
            exact Ideal.Quotient.eq.mpr (by simpa [q] using lift (σ ^ j • y))
      _ = Ideal.Quotient.mk Q (y ^ (q ^ (j + 1))) := by
            rw [map_pow, ih, ← map_pow, ← pow_mul, ← pow_succ]

-- project-zeros · P.M56586 · lines 29–34 · adapted
theorem frobeniusPowerIsPair {v : HeightOneSpectrum (𝓞 K)} {Q : Ideal (𝓞 L)} [hQ : Q.IsPrime]
    (contraction : Q.comap (algebraMap (𝓞 K) (𝓞 L)) = v.asIdeal) {σ : Gal(L/K)}
    (lift : IsArithFrobAt (𝓞 K) σ Q) (j : ℕ) :
    (Q, σ ^ j) ∈ frobeniusPrimePairs (L := L) v j := by
  refine ⟨hQ, contraction, fun y => ?_⟩
  have under : Q.under (𝓞 K) = v.asIdeal := contraction
  simpa only [under] using frobeniusPowerOnResidue lift j y

-- project-zeros · P.M56586 · lines 36–40 · adapted
set_option linter.unusedSectionVars false in
theorem sameResidueActionGivesInertia {v : HeightOneSpectrum (𝓞 K)} {j : ℕ} {Q : Ideal (𝓞 L)}
    {g τ : Gal(L/K)} (hg : (Q, g) ∈ frobeniusPrimePairs (L := L) v j)
    (hτ : (Q, τ) ∈ frobeniusPrimePairs (L := L) v j) : g * τ⁻¹ ∈ Q.inertia Gal(L/K) := by
  intro x
  -- Apply both lifts to τ⁻¹ • x and subtract their congruences.
  have gCongruence := hg.2.2 (τ⁻¹ • x)
  have tauCongruence := hτ.2.2 (τ⁻¹ • x)
  simpa [mul_smul] using sub_mem gCongruence tauCongruence

-- project-zeros · P.M56586 · lines 42–47 · adapted
set_option linter.unusedSectionVars false in
theorem inertiaTranslationPreservesPair {v : HeightOneSpectrum (𝓞 K)} {j : ℕ}
    {x : Ideal (𝓞 L) × Gal(L/K)} (hx : x ∈ frobeniusPrimePairs (L := L) v j)
    {h : Gal(L/K)} (hh : h ∈ x.1.inertia Gal(L/K)) :
    (x.1, h * x.2) ∈ frobeniusPrimePairs (L := L) v j := by
  refine ⟨hx.1, hx.2.1, fun y => ?_⟩
  have inertiaCongruence := hh (x.2 • y)
  have frobeniusCongruence := hx.2.2 y
  have combined := add_mem inertiaCongruence frobeniusCongruence
  rwa [sub_add_sub_cancel, ← mul_smul] at combined

-- project-zeros · P.M56586 · lines 82–111 · adapted
/-- On one prime fibre, translation by τ identifies the compatible lifts with inertia. -/
private noncomputable def inertiaEquivPrimeFibre {v : HeightOneSpectrum (𝓞 K)} {j : ℕ}
    (finitePairs : (frobeniusPrimePairs (L := L) v j).Finite) (Q : Ideal (𝓞 L)) {τ : Gal(L/K)}
    (compatible : (Q, τ) ∈ frobeniusPrimePairs (L := L) v j) :
    Q.inertia Gal(L/K) ≃ ↥(finitePairs.toFinset.filter fun x => x.1 = Q) := by
  let fromInertia (h : Q.inertia Gal(L/K)) :
      ↥(finitePairs.toFinset.filter fun x => x.1 = Q) :=
    ⟨(Q, h.val * τ), Finset.mem_filter.mpr
      ⟨finitePairs.mem_toFinset.mpr (inertiaTranslationPreservesPair compatible h.property), rfl⟩⟩
  let toInertia (x : ↥(finitePairs.toFinset.filter fun x => x.1 = Q)) :
      Q.inertia Gal(L/K) :=
    ⟨x.val.2 * τ⁻¹, by
      obtain ⟨memPairs, samePrime⟩ := Finset.mem_filter.mp x.property
      have atQ : (Q, x.val.2) ∈ frobeniusPrimePairs (L := L) v j := by
        have pairEquality : (Q, x.val.2) = x.val := Prod.ext samePrime.symm rfl
        rw [pairEquality]
        exact finitePairs.mem_toFinset.mp memPairs
      exact sameResidueActionGivesInertia atQ compatible⟩
  exact
    { toFun := fromInertia
      invFun := toInertia
      left_inv := fun h => Subtype.ext (by change h.val * τ * τ⁻¹ = h.val; simp [mul_assoc])
      right_inv := fun x => by
        have samePrime := (Finset.mem_filter.mp x.property).2
        apply Subtype.ext
        exact Prod.ext samePrime.symm (by change x.val.2 * τ⁻¹ * τ = x.val.2; simp [mul_assoc]) }

-- project-zeros · P.M56586 · lines 94–116 · adapted
/-- A nontrivial finite-group character has zero total by left translation. -/
private theorem nontrivialCharacterSumZero {G : Type} [Group G] [Fintype G]
    (χ : G →* ℂˣ) (h : G) (differentFromOne : χ h ≠ 1) :
    (∑ g : G, (χ g : ℂ)) = 0 := by
  have reindex : (∑ g : G, (χ (h * g) : ℂ)) = ∑ g : G, (χ g : ℂ) :=
    Equiv.sum_comp (Equiv.mulLeft h) (fun g => (χ g : ℂ))
  simp only [map_mul, Units.val_mul, ← Finset.mul_sum] at reindex
  have scalarNonzero : (χ h : ℂ) - 1 ≠ 0 :=
    sub_ne_zero.mpr fun eqOne => differentFromOne (Units.val_eq_one.mp eqOne)
  have productZero : ((χ h : ℂ) - 1) * (∑ g : G, (χ g : ℂ)) = 0 := by
    rw [sub_mul, one_mul, reindex, sub_self]
  exact (mul_eq_zero.mp productZero).resolve_left scalarNonzero

-- project-zeros · P.M56586 · lines 69–116 · adapted
private theorem fibreSumMatchesHeckePower (ψ : Gal(L/K) →* ℂˣ) (c : HeckeCharacter K)
    (realizes : matchesAtFinitePrimes ψ c) (v : HeightOneSpectrum (𝓞 K)) (j : ℕ) (hj : 1 ≤ j)
    (finitePairs : (frobeniusPrimePairs (L := L) v j).Finite)
    {Q : Ideal (𝓞 L)} {g : Gal(L/K)} (atQ : (Q, g) ∈ frobeniusPrimePairs (L := L) v j) :
    (∑ x ∈ finitePairs.toFinset with x.1 = Q, (ψ x.2 : ℂ)) =
      ∑ x ∈ finitePairs.toFinset with x.1 = Q, c.toFun v.asIdeal ^ j := by
  let _ : Q.IsPrime := atQ.1
  have contraction : Q.under (𝓞 K) = v.asIdeal := atQ.2.1
  let _ : Q.IsMaximal :=
    Ideal.isMaximal_of_isIntegral_of_isMaximal_under Q (by rw [contraction]; exact v.isMaximal)
  obtain ⟨σ, lift⟩ := IsArithFrobAt.exists_of_isInvariant (𝓞 K) Gal(L/K) Q
  have heckeValue := realizes Q σ lift
  rw [contraction] at heckeValue
  have powerPair := frobeniusPowerIsPair atQ.2.1 lift j
  by_cases trivial : ∀ h ∈ Q.inertia Gal(L/K), ψ h = 1
  · rw [ite_eq_left trivial] at heckeValue
    refine Finset.sum_congr rfl fun x hx => ?_
    obtain ⟨memPairs, samePrime⟩ := Finset.mem_filter.mp hx
    have pair : (Q, x.2) ∈ frobeniusPrimePairs (L := L) v j := by
      rw [← samePrime]
      exact finitePairs.mem_toFinset.mp memPairs
    have relativeValue := trivial _ (sameResidueActionGivesInertia pair powerPair)
    rw [map_mul, map_inv, mul_inv_eq_one, map_pow] at relativeValue
    rw [heckeValue, relativeValue, Units.val_pow_eq_pow_val]
  · rw [ite_eq_right trivial] at heckeValue
    rw [heckeValue, zero_pow (by omega), Finset.sum_const_zero]
    have nontrivialOnInertia : ∃ h ∈ Q.inertia Gal(L/K), ψ h ≠ 1 := by
      simpa only [not_forall, exists_prop] using trivial
    obtain ⟨h, inInertia, differentFromOne⟩ := nontrivialOnInertia
    let _ : Fintype (Q.inertia Gal(L/K)) := Fintype.ofFinite _
    let χ := ψ.comp (Q.inertia Gal(L/K)).subtype
    let hI : Q.inertia Gal(L/K) := ⟨h, inInertia⟩
    have cancel : (∑ k : Q.inertia Gal(L/K), (χ k : ℂ)) = 0 :=
      nontrivialCharacterSumZero χ hI differentFromOne
    let fibre := finitePairs.toFinset.filter fun x => x.1 = Q
    let parametrization := inertiaEquivPrimeFibre finitePairs Q powerPair
    change (∑ x ∈ fibre, (ψ x.2 : ℂ)) = 0
    calc
      (∑ x ∈ fibre, (ψ x.2 : ℂ)) = ∑ k : Q.inertia Gal(L/K), (ψ (k.val * σ ^ j) : ℂ) := by
        rw [← Finset.sum_coe_sort]
        exact (Fintype.sum_equiv parametrization _ _ (fun _ => rfl)).symm
      _ = (∑ k : Q.inertia Gal(L/K), (χ k : ℂ)) * (ψ (σ ^ j) : ℂ) := by
        simp only [Finset.sum_mul, map_mul, Units.val_mul, χ, MonoidHom.comp_apply, Subgroup.subtype_apply]
      _ = 0 := by rw [cancel, zero_mul]

end InertiaPairs

-- project-zeros · P.M56586 · lines 51–121 · adapted
theorem averageFrobeniusEqualsHeckePower [IsGalois K L] (ψ : Gal(L/K) →* ℂˣ)
    (c : HeckeCharacter K) (realizes : matchesAtFinitePrimes ψ c)
    (v : HeightOneSpectrum (𝓞 K)) (j : ℕ) (hj : 1 ≤ j) :
    averageFrobeniusValue (fun g => (ψ g : ℂ)) v j = c.toFun v.asIdeal ^ j := by
  classical
  let S := frobeniusPrimePairs (L := L) v j
  change (∑ᶠ x ∈ S, (ψ x.2 : ℂ)) / (S.ncard : ℂ) = _
  have finitePairs : S.Finite := by
    refine ((IsDedekindDomain.primesOver_finite v.asIdeal (𝓞 L)).prod
      (Set.finite_univ (α := Gal(L/K)))).subset ?_
    rintro ⟨Q, g⟩ ⟨prime, contraction, _⟩
    exact ⟨⟨prime, ⟨contraction.symm⟩⟩, Set.mem_univ _⟩
  have vMaximal := v.isMaximal
  obtain ⟨Q₀, maximalQ₀, aboveV⟩ :=
    Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 L) v.asIdeal
  obtain ⟨σ₀, lift⟩ := IsArithFrobAt.exists_of_isInvariant (𝓞 K) Gal(L/K) Q₀
  have onePair : (Q₀, σ₀ ^ j) ∈ S := frobeniusPowerIsPair aboveV.over.symm lift j
  have countNonzero : (S.ncard : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Set.ncard_ne_zero_of_mem onePair finitePairs)
  let F := finitePairs.toFinset
  have mapsToPrimeImage (x : Ideal (𝓞 L) × Gal(L/K)) (hx : x ∈ F) :
      x.1 ∈ F.image Prod.fst := Finset.mem_image_of_mem _ hx
  have perFibre (Q : Ideal (𝓞 L)) (hQ : Q ∈ F.image Prod.fst) :
      (∑ x ∈ F with x.1 = Q, (ψ x.2 : ℂ)) = ∑ x ∈ F with x.1 = Q, c.toFun v.asIdeal ^ j := by
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hQ
    exact fibreSumMatchesHeckePower ψ c realizes v j hj finitePairs (finitePairs.mem_toFinset.mp hx)
  have total : (∑ᶠ x ∈ S, (ψ x.2 : ℂ)) = S.ncard * c.toFun v.asIdeal ^ j := by
    rw [finsum_mem_eq_finite_toFinset_sum _ finitePairs, Set.ncard_eq_toFinset_card S finitePairs]
    change (∑ x ∈ F, (ψ x.2 : ℂ)) = F.card * c.toFun v.asIdeal ^ j
    rw [← Finset.sum_fiberwise_of_maps_to mapsToPrimeImage, Finset.sum_congr rfl perFibre,
      Finset.sum_fiberwise_of_maps_to mapsToPrimeImage, Finset.sum_const, nsmul_eq_mul]
  rw [total, mul_div_cancel_left₀ _ countNonzero]

end InertiaFrobeniusAverageTeaching
