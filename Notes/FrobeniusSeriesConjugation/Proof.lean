module

public import P.Zeta.A.ArtinLogSeriesData
public import Mathlib.Tactic.Group

@[expose] public section

/-!
Project-zeros: P.M88876:14–32 and P.M55677:141–162.
Conjugation first transports the primes counted in a Frobenius share.
Then it reindexes the power fibres in each logarithmic-series term.
-/

namespace FrobeniusSeriesConjugationTeaching

open NumberField IsDedekindDomain ZetaTheory
open scoped Pointwise Classical

noncomputable section

variable {M : Type} [Field M] [NumberField M] [IsGalois ℚ M]

private def primesWithFrobenius (p : ℕ) (c : Gal(M/ℚ)) :=
  {P : Ideal (𝓞 M) // P ∈ (Ideal.span {(p : ℤ)}).primesOver (𝓞 M) ∧ IsArithFrobAt ℤ c P}

omit [IsGalois ℚ M] in
private theorem primeAboveStable (τ : Gal(M/ℚ)) {p : ℕ} {P : Ideal (𝓞 M)}
    (above : P ∈ (Ideal.span {(p : ℤ)}).primesOver (𝓞 M)) :
    τ • P ∈ (Ideal.span {(p : ℤ)}).primesOver (𝓞 M) := by
  obtain ⟨prime, liesOver⟩ := above
  exact ⟨inferInstance, inferInstance⟩

/-- Transport the counted prime in the same direction as its Frobenius element. -/
private def conjugationOfFrobeniusPrimes (p : ℕ) (c τ : Gal(M/ℚ)) :
    primesWithFrobenius p c ≃ primesWithFrobenius p (τ * c * τ⁻¹) where
  toFun := fun P => ⟨τ • P.1, primeAboveStable τ P.2.1, P.2.2.conj τ⟩
  invFun := fun P =>
    ⟨τ⁻¹ • P.1, primeAboveStable τ⁻¹ P.2.1, by
      have transported := P.2.2.conj τ⁻¹
      have conjugateBack : τ⁻¹ * (τ * c * τ⁻¹) * (τ⁻¹)⁻¹ = c := by group
      rw [conjugateBack] at transported
      exact transported⟩
  left_inv := fun P => Subtype.ext (inv_smul_smul τ P.1)
  right_inv := fun P => Subtype.ext (smul_inv_smul τ P.1)

-- project-zeros · P.M88876 · lines 14–32 · w139192 · adapted
set_option linter.unusedSectionVars false in
theorem frobeniusShareInvariantByTransport (c τ : Gal(M/ℚ)) (p : ℕ) :
    ZeroEstimates.frobeniusShare M (τ * c * τ⁻¹) p = ZeroEstimates.frobeniusShare M c p := by
  unfold ZeroEstimates.frobeniusShare
  split_ifs
  · have sameNumerator :
        Nat.card (primesWithFrobenius p (τ * c * τ⁻¹)) = Nat.card (primesWithFrobenius p c) :=
      (Nat.card_congr (conjugationOfFrobeniusPrimes p c τ)).symm
    -- The denominator counts all primes above p and does not change.
    change (Nat.card (primesWithFrobenius p (τ * c * τ⁻¹)) : ℝ) / _ =
      (Nat.card (primesWithFrobenius p c) : ℝ) / _
    rw [sameNumerator]
  · rfl

/-- Reindex the entire group by its conjugation automorphism.
The power condition and the class-invariant weight then both transport. -/
private theorem sumConjugatePowerFibre {G : Type*} [Group G] [Fintype G]
    (τ σ : G) (j : ℕ) (weight : G → ℝ)
    (invariant : ∀ c, weight (τ * c * τ⁻¹) = weight c) :
    (∑ c with c ^ j = τ * σ * τ⁻¹, weight c) = ∑ c with c ^ j = σ, weight c := by
  classical
  let conjugation := MulAut.conj τ
  let term (c : G) := if c ^ j = conjugation σ then weight c else 0
  have transportsTerm (c : G) :
      term (conjugation c) = if c ^ j = σ then weight c else 0 := by
    have samePowerCondition : conjugation c ^ j = conjugation σ ↔ c ^ j = σ := by
      rw [← map_pow]
      exact conjugation.injective.eq_iff
    have sameWeight : weight (conjugation c) = weight c := invariant c
    simp only [term, samePowerCondition, sameWeight]
  rw [Finset.sum_filter, Finset.sum_filter]
  change ∑ c, term c = ∑ c, if c ^ j = σ then weight c else 0
  rw [← conjugation.toEquiv.sum_comp term]
  exact Finset.sum_congr rfl fun c _ => transportsTerm c

-- project-zeros · P.M55677 · lines 141–162 · w889552 · adapted
theorem frobeniusLogSeriesInvariantByReindexing (σ τ : Gal(M/ℚ)) (s : ℂ) :
    frobeniusLogSeries (τ * σ * τ⁻¹) s = frobeniusLogSeries σ s := by
  unfold frobeniusLogSeries
  refine tsum_congr fun pj => ?_
  unfold frobeniusPowerTerm
  rw [sumConjugatePowerFibre τ σ pj.2 (fun c => ZeroEstimates.frobeniusShare M c pj.1)
    (fun c => frobeniusShareInvariantByTransport c τ pj.1)]

end
end FrobeniusSeriesConjugationTeaching
