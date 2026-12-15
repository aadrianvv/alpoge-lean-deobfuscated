module

public import P.Zeta.A.ArtinLogSeriesAnalyticBounds
public import P.Zeta.F.FrobeniusPairsAndHeckeCharacterAverages
public import P.Zeta.F.FrobeniusShareSeriesBounds
public import P.Zeta.F.FiniteEulerProductAnalyticProperties
public import P.Zeta.I.InducedCharacterFromFixedField
public import P.Zeta.I.InducedFrobeniusSeriesOverRationals
public import P.Zeta.U.UnramifiedFrobeniusShareAverageIdentity

/-!
Project-zeros · P.M55677 · lines 26–64, 66–117, 122–139 · adapted.
The unramified and ramified prime-power terms partition the same derivative
series. Two changes of index use the same zero-off-image argument, in opposite
directions.
-/

@[expose] public section

namespace RamifiedEulerCorrection

open NumberField IsDedekindDomain
open ZetaTheory ZetaTheory.LocalFactors ZetaTheory.LocalFactors.CharacterMap
open scoped Classical

variable {M : Type} [Field M] [NumberField M]

/-- Restrict or extend a complex series along an injection, once its values
agree on the image and the larger series is zero elsewhere. -/
private theorem hasSumAcrossSupport {ι κ : Type*} (e : ι → κ) (injective : Function.Injective e)
    {small : ι → ℂ} {large : κ → ℂ} {total : ℂ}
    (outside : ∀ i ∉ Set.range e, large i = 0)
    (inside : ∀ i, small i = large (e i)) : HasSum small total ↔ HasSum large total := by
  rw [show small = large ∘ e from funext inside]
  exact injective.hasSum_iff outside

-- P.M55677 · lines 35–46 · adapted: the arithmetic indexing of positive prime powers.
private noncomputable def rationalNormIndex
    (vj : HeightOneSpectrum (𝓞 ℚ) × ℕ) : ℕ × ℕ :=
  (Ideal.absNorm vj.1.asIdeal, vj.2 + 1)

private theorem rationalNormIndex_injective : Function.Injective rationalNormIndex := by
  intro left right sameIndex
  exact Prod.ext (abs_norm_injective_rat (congrArg Prod.fst sameIndex))
    (Nat.succ.inj (congrArg Prod.snd sameIndex))

private theorem positivePrimePowerInImage {p j : ℕ} (prime : p.Prime) (positive : 1 ≤ j) :
    (p, j) ∈ Set.range rationalNormIndex := by
  obtain ⟨v, normEq⟩ := exists_rat_prime_absNorm_eq prime
  exact ⟨(v, j - 1), Prod.ext normEq (Nat.sub_add_cancel positive)⟩

/-- Each Frobenius element `c` contributes to exactly one external label,
namely `σ = c ^ j`. This interchange is finite. -/
private theorem sumThroughPowers {G : Type*} [Group G] [Fintype G]
    (j : ℕ) (weight φ : G → ℂ) :
    (∑ σ, φ σ * ∑ c ∈ Finset.univ.filter (fun c : G => c ^ j = σ), weight c) =
      ∑ c, weight c * φ (c ^ j) := by
  calc
    _ = ∑ σ, ∑ c : G, if c ^ j = σ then weight c * φ σ else 0 := by
      refine Finset.sum_congr rfl fun σ _ => ?_
      simp only [Finset.sum_filter, Finset.mul_sum]
      refine Finset.sum_congr rfl fun c _ => ?_
      split_ifs
      · exact mul_comm _ _
      · exact mul_zero _
    _ = _ := by
      rw [Finset.sum_comm]
      simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true]

-- P.M55677 · lines 50–64 · adapted: factor the common analytic weight before using
-- the unramified average identity. At a discriminant prime the shares are zero.
private theorem weightedFrobeniusCoefficient [IsGalois ℚ M] (φ : Gal(M/ℚ) → ℂ)
    (v : HeightOneSpectrum (𝓞 ℚ)) (j : ℕ) (s : ℂ) :
    (∑ σ, φ σ * frobeniusPowerTerm (ZeroEstimates.frobeniusShare M) σ s
      (rationalNormIndex (v, j))) =
      if ¬ ((Ideal.absNorm v.asIdeal : ℕ) : ℤ) ∣ discr M then
        averageFrobeniusValue (K := ℚ) φ v (j + 1) * Complex.log (Ideal.absNorm v.asIdeal : ℂ) *
          (Ideal.absNorm v.asIdeal : ℂ) ^ (-(((j : ℂ) + 1) * s))
      else 0 := by
  let p := Ideal.absNorm v.asIdeal
  let k := j + 1
  have pPrime : p.Prime := abs_norm_prime_rat v
  have kPositive : 1 ≤ k := Nat.succ_le_succ (Nat.zero_le j)
  calc
    _ = (∑ σ, φ σ * ∑ c ∈ Finset.univ.filter (fun c : Gal(M/ℚ) => c ^ k = σ),
        (ZeroEstimates.frobeniusShare M c p : ℂ)) * Complex.log (p : ℂ) *
          (p : ℂ) ^ (-((k : ℂ) * s)) := by
      rw [Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun σ _ => ?_
      change φ σ * (if p.Prime ∧ 1 ≤ k then
        ((Real.log p * ∑ c ∈ Finset.univ.filter (fun c : Gal(M/ℚ) => c ^ k = σ),
            ZeroEstimates.frobeniusShare M c p : ℝ) : ℂ) * (p : ℂ) ^ (-((k : ℂ) * s))
        else 0) = _
      rw [ite_eq_left ⟨pPrime, kPositive⟩]
      push_cast
      ring
    _ = _ := by
      rw [sumThroughPowers]
      by_cases discriminantPrime : (p : ℤ) ∣ discr M
      · have sharesZero (c : Gal(M/ℚ)) : ZeroEstimates.frobeniusShare M c p = 0 := by
          change (if p.Prime ∧ ¬ (p : ℤ) ∣ discr M then _ else 0) = 0
          rw [ite_eq_right (fun condition => condition.2 discriminantPrime)]
        change _ = if ¬ (p : ℤ) ∣ discr M then _ else 0
        rw [ite_eq_right (not_not_intro discriminantPrime)]
        simp only [sharesZero, Complex.ofReal_zero, zero_mul, Finset.sum_const_zero]
      · change _ = if ¬ (p : ℤ) ∣ discr M then _ else 0
        rw [ite_eq_left discriminantPrime,
          sum_frobeniusShare_mul_eq_average φ v discriminantPrime k kPositive]
        dsimp only [k]
        push_cast
        rfl

variable [IsGalois ℚ M]

/-- The weighted sum of Frobenius series is supported on powers of primes not
dividing the discriminant. The half-plane hypothesis gives convergence before
the change of index. -/
theorem sumOfUnramifiedTerms (φ : Gal(M/ℚ) → ℂ) {s : ℂ} (hs : 1 < s.re) :
    HasSum (fun vj : HeightOneSpectrum (𝓞 ℚ) × ℕ =>
      if ¬ ((Ideal.absNorm vj.1.asIdeal : ℕ) : ℤ) ∣ discr M then
        averageFrobeniusValue (K := ℚ) φ vj.1 (vj.2 + 1) * Complex.log (Ideal.absNorm vj.1.asIdeal : ℂ) *
          (Ideal.absNorm vj.1.asIdeal : ℂ) ^ (-(((vj.2 : ℂ) + 1) * s))
      else 0) (∑ σ, φ σ * frobeniusLogSeries σ s) := by
  let grouped (pj : ℕ × ℕ) : ℂ :=
    ∑ σ, φ σ * frobeniusPowerTerm (ZeroEstimates.frobeniusShare M) σ s pj
  have groupSum : HasSum grouped (∑ σ, φ σ * frobeniusLogSeries σ s) :=
    hasSum_sum fun σ _ => (summable_frobeniusPowerTerm σ hs).hasSum.mul_left (φ σ)
  refine (hasSumAcrossSupport rationalNormIndex rationalNormIndex_injective
    (large := grouped) ?_ ?_).mpr groupSum
  · rintro ⟨p, j⟩ outside
    have inactive : ¬ (p.Prime ∧ 1 ≤ j) := fun h =>
      outside (positivePrimePowerInImage h.1 h.2)
    change (∑ σ, φ σ * frobeniusPowerTerm (ZeroEstimates.frobeniusShare M) σ s (p, j)) = 0
    calc
      _ = ∑ σ : Gal(M/ℚ), (0 : ℂ) := by
        refine Finset.sum_congr rfl fun σ _ => ?_
        change φ σ * (if p.Prime ∧ 1 ≤ j then _ else 0) = 0
        rw [ite_eq_right inactive, mul_zero]
      _ = 0 := by simp
  · rintro ⟨v, j⟩
    exact (weightedFrobeniusCoefficient φ v j s).symm

-- P.M55677 · lines 78–88, 98–117 · adapted.
-- This relative calculation needs only the already realized character and
-- a finite set below. Keep the fixed-field construction out of this proof.
private theorem relativeEulerCorrection
    {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] [IsGalois K L]
    (badBase : Set (HeightOneSpectrum (𝓞 ℚ))) (finiteBase : badBase.Finite)
    (ψ : Gal(L/K) →* ℂˣ) (character : HeckeCharacter K)
    (finiteMatch : matchesAtFinitePrimes ψ character) :
    ∃ E : ℂ → ℂ, Differentiable ℂ E ∧ (∀ s : ℂ, 0 < s.re → E s ≠ 0) ∧
      (∃ C : ℝ, ∀ s : ℂ, 0 ≤ s.re → ‖E s‖ ≤ C) ∧
      (∃ c : ℝ, 0 < c ∧ ∀ s : ℂ, 2 ≤ s.re → c ≤ ‖E s‖) ∧
      ∀ s : ℂ, 0 < s.re → HasSum (fun q : HeightOneSpectrum (𝓞 K) × ℕ =>
        if ∃ v ∈ badBase, q.1.asIdeal.comap (algebraMap (𝓞 ℚ) (𝓞 K)) = v.asIdeal then
          averageFrobeniusValue (fun g => (ψ g : ℂ)) q.1 (q.2 + 1) *
            Complex.log (Ideal.absNorm q.1.asIdeal : ℂ) *
            (Ideal.absNorm q.1.asIdeal : ℂ) ^ (-(((q.2 : ℂ) + 1) * s))
        else 0) (deriv E s / E s) := by
  let overBadBase : Set (HeightOneSpectrum (𝓞 K)) :=
    {w | ∃ v ∈ badBase, w.asIdeal.comap (algebraMap (𝓞 ℚ) (𝓞 K)) = v.asIdeal}
  have finiteAbove : overBadBase.Finite := finite_primes_above5 finiteBase
  let places := finiteAbove.toFinset
  let norm (w : HeightOneSpectrum (𝓞 K)) := Ideal.absNorm w.asIdeal
  let value (w : HeightOneSpectrum (𝓞 K)) := character.toFun w.asIdeal
  have normAtLeastTwo : ∀ w ∈ places, 2 ≤ norm w := fun w _ => two_le_place_absNorm w
  have boundedValue : ∀ w ∈ places, ‖value w‖ ≤ 1 := fun w _ => character.norm_le_one w.asIdeal
  let E := finiteEulerProd places norm value
  refine ⟨E, finiteEulerProd_differentiable _ _ _ normAtLeastTwo,
    fun s hs => finiteEulerProd_ne_zero _ _ _ normAtLeastTwo boundedValue hs,
    finiteEulerProd_bounded_re_nonneg _ _ _ normAtLeastTwo boundedValue,
    finiteEulerProd_lower_bound_re_ge_two _ _ _ normAtLeastTwo boundedValue, ?_⟩
  intro s hs
  have finiteProductSum :=
    hasSum_logDeriv_finiteEulerProd places norm value normAtLeastTwo boundedValue (s := s) hs
  let inclusion (q : places × ℕ) : HeightOneSpectrum (𝓞 K) × ℕ := (q.1.val, q.2)
  have noCollisions : Function.Injective inclusion :=
    Subtype.val_injective.prodMap Function.injective_id
  let relativeTerms (q : HeightOneSpectrum (𝓞 K) × ℕ) : ℂ :=
    if q.1 ∈ overBadBase then
      averageFrobeniusValue (fun g => (ψ g : ℂ)) q.1 (q.2 + 1) *
        Complex.log (norm q.1 : ℂ) * (norm q.1 : ℂ) ^ (-(((q.2 : ℂ) + 1) * s))
    else 0
  change HasSum relativeTerms (deriv E s / E s)
  refine (hasSumAcrossSupport inclusion noCollisions (large := relativeTerms) ?_ ?_).mp
    finiteProductSum
  · intro q outside
    change (if q.1 ∈ overBadBase then _ else 0) = 0
    refine ite_eq_right fun membership => outside ?_
    exact ⟨(⟨q.1, finiteAbove.mem_toFinset.mpr membership⟩, q.2), rfl⟩
  · rintro ⟨⟨w, hw⟩, j⟩
    have above : w ∈ overBadBase := finiteAbove.mem_toFinset.mp hw
    change _ = if w ∈ overBadBase then _ else 0
    rw [ite_eq_left above, average_frob_eq_hecke_char_pow ψ character finiteMatch w (j + 1)
      (Nat.succ_le_succ (Nat.zero_le j))]

-- P.M55677 · lines 66–117 · adapted. Specialize to the fixed field, then
-- regroup the relative prime powers over the rational primes they lie over.
/-- The missing ramified terms have the logarithmic derivative of a finite,
entire Euler correction as their sum. The Hecke realization is an input. -/
theorem existsRamifiedEulerFactor (hR : galoisCharacterRealization)
    (H : Subgroup Gal(M/ℚ)) (ψ : H →* ℂˣ) :
    ∃ E : ℂ → ℂ, Differentiable ℂ E ∧ (∀ s : ℂ, 0 < s.re → E s ≠ 0) ∧
      (∃ C : ℝ, ∀ s : ℂ, 0 ≤ s.re → ‖E s‖ ≤ C) ∧
      (∃ c : ℝ, 0 < c ∧ ∀ s : ℂ, 2 ≤ s.re → c ≤ ‖E s‖) ∧
      ∀ s : ℂ, 1 < s.re → HasSum (fun vj : HeightOneSpectrum (𝓞 ℚ) × ℕ =>
        if ((Ideal.absNorm vj.1.asIdeal : ℕ) : ℤ) ∣ discr M then
          averageFrobeniusValue (K := ℚ) (inducedCharacter H ψ) vj.1 (vj.2 + 1) *
            Complex.log (Ideal.absNorm vj.1.asIdeal : ℂ) *
            (Ideal.absNorm vj.1.asIdeal : ℂ) ^ (-(((vj.2 : ℂ) + 1) * s))
        else 0) (deriv E s / E s) := by
  obtain ⟨character, realized, _⟩ :=
    hR (IntermediateField.fixedField H) M (transportedCharacter H ψ)
  have finiteMatch : matchesAtFinitePrimes (transportedCharacter H ψ) character := realized
  let badBase : Set (HeightOneSpectrum (𝓞 ℚ)) :=
    {v | ((Ideal.absNorm v.asIdeal : ℕ) : ℤ) ∣ discr M}
  have finiteBase : badBase.Finite := finite_rat_primes_dvd_discr M
  obtain ⟨E, entire, nonzero, upper, lower, relativeSum⟩ :=
    relativeEulerCorrection (K := IntermediateField.fixedField H) (L := M)
      badBase finiteBase (transportedCharacter H ψ) character finiteMatch
  refine ⟨E, entire, nonzero, upper, lower, fun s hs => ?_⟩
  rw [inducedCharacter_eq_inducedFunction_pullback H ψ]
  have positive : 0 < s.re := lt_trans (by norm_num) hs
  have onRationals := hasSum_frob_dirichlet_over_rat (K := IntermediateField.fixedField H)
    (fun g => (transportedCharacter H ψ g : ℂ)) badBase (s := s)
    (t := deriv E s / E s) (relativeSum s positive)
  convert onRationals using 1
  funext vj
  by_cases divides : ((Ideal.absNorm vj.1.asIdeal : ℕ) : ℤ) ∣ discr M
  · rw [ite_eq_left divides, ite_eq_left (show vj.1 ∈ badBase from divides)]
  · rw [ite_eq_right divides, ite_eq_right (show vj.1 ∉ badBase from divides)]

-- P.M55677 · lines 122–139 · adapted.
/-- Adding the two complementary prime masks gives the negative derivative of
the original Artin logarithmic series. Only the finite factor is subtracted. -/
theorem inducedSeriesFromEulerCorrection (hR : galoisCharacterRealization)
    (H : Subgroup Gal(M/ℚ)) (ψ : H →* ℂˣ) :
    ∃ E : ℂ → ℂ, Differentiable ℂ E ∧ (∀ s : ℂ, 0 < s.re → E s ≠ 0) ∧
      (∃ C : ℝ, ∀ s : ℂ, 0 ≤ s.re → ‖E s‖ ≤ C) ∧
      (∃ c : ℝ, 0 < c ∧ ∀ s : ℂ, 2 ≤ s.re → c ≤ ‖E s‖) ∧
      ∀ s : ℂ, 1 < s.re → ∑ σ, inducedCharacter H ψ σ * frobeniusLogSeries σ s =
        -deriv (artinLogSeries (inducedCharacter H ψ)) s - deriv E s / E s := by
  obtain ⟨E, entire, nonzero, upper, lower, ramifiedSum⟩ := existsRamifiedEulerFactor hR H ψ
  refine ⟨E, entire, nonzero, upper, lower, fun s hs => ?_⟩
  let φ := inducedCharacter H ψ
  have splitSum := (sumOfUnramifiedTerms φ hs).add (ramifiedSum s hs)
  have allPrimeTerms : HasSum (fun vj : HeightOneSpectrum (𝓞 ℚ) × ℕ =>
      averageFrobeniusValue (K := ℚ) φ vj.1 (vj.2 + 1) * Complex.log (Ideal.absNorm vj.1.asIdeal : ℂ) *
        (Ideal.absNorm vj.1.asIdeal : ℂ) ^ (-(((vj.2 : ℂ) + 1) * s)))
      ((∑ σ, φ σ * frobeniusLogSeries σ s) + deriv E s / E s) :=
    splitSum.congr_fun fun vj => by
      by_cases divides : ((Ideal.absNorm vj.1.asIdeal : ℕ) : ℤ) ∣ discr M <;> simp [divides, φ]
  change ∑ σ, φ σ * frobeniusLogSeries σ s = -deriv (artinLogSeries φ) s - deriv E s / E s
  rw [(hasDerivAt_artinLogSeries φ hs).deriv, allPrimeTerms.tsum_eq]
  ring

end RamifiedEulerCorrection
