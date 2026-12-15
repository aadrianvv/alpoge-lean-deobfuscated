module
public import P.Zeta.I.InducedCharacterStatements
public import Mathlib.GroupTheory.FiniteAbelian.Duality
public import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
public import Mathlib.Analysis.Complex.Polynomial.Basic

@[expose] public section

/-!
# Cyclic induced characters and a conjugator fibre

Summing over the dual of the cyclic subgroup tests whether a conjugate of
`g` equals `σ`. The subgroup order cancels the induction factor. A nonempty
conjugator fibre is then identified with the centralizer of `σ`.
-/

namespace CyclicCharacterOrthogonalityTeaching

open ZetaTheory
open scoped Classical IsMulCommutative

section FiniteAbelianDual

variable {H : Type*} [Group H] [IsMulCommutative H] [Finite H]

-- Project zeros · P.M16789 · lines 20–23 · w498246 · adapted
theorem complexRootsForGroupExponent : HasEnoughRootsOfUnity ℂ (Monoid.exponent H) := by
  have : NeZero ((Monoid.exponent H : ℕ) : ℂ) :=
    ⟨Nat.cast_ne_zero.mpr Monoid.exponent_ne_zero_of_finite⟩
  infer_instance

-- Project zeros · P.M16789 · lines 25–27 · w210180 · adapted
theorem dualCardinality : Nat.card (H →* ℂˣ) = Nat.card H := by
  have := complexRootsForGroupExponent (H := H)
  exact CommGroup.card_monoidHom_of_hasEnoughRootsOfUnity H ℂ

-- Project zeros · P.M16789 · lines 29–32 · w828331 · adapted
theorem complexDualFinite : Finite (H →* ℂˣ) := by
  apply Nat.finite_of_card_ne_zero
  rw [dualCardinality]
  exact Nat.card_pos.ne'

end FiniteAbelianDual

-- Project zeros · P.M16789 · lines 34–37 · v726842 · adapted
/-- The order of the finite group gives a positive power of the character value
equal to one. In particular, complex conjugation agrees with inversion. -/
theorem characterValueNormOne {H : Type*} [Group H] [IsMulCommutative H] [Finite H]
    (ψ : H →* ℂˣ) (h : H) : ‖(ψ h : ℂ)‖ = 1 := by
  have valuePower : (ψ h : ℂ) ^ Nat.card H = 1 := by
    rw [← Units.val_pow_eq_pow_val, ← map_pow, pow_card_eq_one', map_one, Units.val_one]
  exact Complex.norm_eq_one_of_pow_eq_one valuePower Nat.card_pos.ne'

section FiniteAbelianDual

variable {H : Type*} [Group H] [IsMulCommutative H] [Finite H]

-- Project zeros · P.M16789 · lines 39–42 · w583053 · adapted
theorem conjugateCharacterTimesCharacter (ψ : H →* ℂˣ) (a b : H) :
    starRingEnd ℂ (ψ a : ℂ) * ψ b = (ψ (a⁻¹ * b) : ℂ) := by
  rw [← Complex.inv_eq_conj (characterValueNormOne ψ a), map_mul, Units.val_mul, map_inv,
    Units.val_inv_eq_inv_val]

-- Project zeros · P.M16789 · lines 44–62 · v964026 · adapted
/-- At the identity, every summand is one. Else a character nontrivial at the
given element permutes the sum and multiplies its value by a nontrivial scalar. -/
theorem characterSumDetectsIdentity (k : H) :
    ∑ᶠ ψ : H →* ℂˣ, (ψ k : ℂ) = if k = 1 then (Nat.card H : ℂ) else 0 := by
  have := complexRootsForGroupExponent (H := H)
  have := complexDualFinite (H := H)
  let := Fintype.ofFinite (H →* ℂˣ)
  rw [finsum_eq_sum_of_fintype]
  split_ifs with atIdentity
  · subst k
    simp only [map_one, Units.val_one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
    rw [← Nat.card_eq_fintype_card, dualCardinality]
  · obtain ⟨φ, nontrivialValue⟩ :=
      CommGroup.exists_apply_ne_one_of_hasEnoughRootsOfUnity H ℂ atIdentity
    have twistKeepsSum :
        ∑ ψ : H →* ℂˣ, (ψ k : ℂ) = (φ k : ℂ) * ∑ ψ : H →* ℂˣ, (ψ k : ℂ) := by
      rw [Finset.mul_sum]
      exact (Fintype.sum_equiv (Equiv.mulLeft φ) _ _ fun ψ => by simp).symm
    by_contra sumNonzero
    have valueOne : (φ k : ℂ) = 1 := by
      apply mul_right_cancel₀ sumNonzero
      simpa only [one_mul] using twistKeepsSum.symm
    exact nontrivialValue (Units.ext valueOne)

-- Project zeros · P.M16789 · lines 64–69 · w775305 · adapted
theorem characterSumDetectsEquality (s h : H) :
    ∑ᶠ ψ : H →* ℂˣ, starRingEnd ℂ (ψ s : ℂ) * ψ h =
      if h = s then (Nat.card H : ℂ) else 0 := by
  simp_rw [conjugateCharacterTimesCharacter]
  rw [characterSumDetectsIdentity]
  exact if_congr (inv_mul_eq_one.trans eq_comm) rfl rfl

end FiniteAbelianDual

-- Project zeros · P.M16789 · lines 73–97 · w625770 · adapted
/-- If `g = c * σ * c⁻¹`, the fibre maps to the centralizer by left multiplying
by `c⁻¹`. The inverse left multiplies by `c`. -/
theorem conjugatorFibreCardinality {G : Type*} [Group G] [Fintype G] (σ g : G) :
    ((Finset.univ.filter fun x : G => x⁻¹ * g * x = σ).card : ℂ) =
      if IsConj σ g then (Nat.card (Subgroup.centralizer {σ}) : ℂ) else 0 := by
  by_cases isConjugate : IsConj σ g
  · rw [ite_eq_left isConjugate]
    obtain ⟨c, rfl⟩ := isConj_iff.mp isConjugate
    let fibre := {x : G // x⁻¹ * (c * σ * c⁻¹) * x = σ}
    let translateFibre : fibre ≃ Subgroup.centralizer {σ} := by
      refine
        { toFun := fun x => ⟨c⁻¹ * x.1, ?_⟩
          invFun := fun z => ⟨c * z.1, ?_⟩
          left_inv := fun x => Subtype.ext (mul_inv_cancel_left c x.1)
          right_inv := fun z => Subtype.ext (inv_mul_cancel_left c z.1) }
      · rw [Subgroup.mem_centralizer_singleton_iff]
        calc
          c⁻¹ * x.1 * σ = c⁻¹ * x.1 * (x.1⁻¹ * (c * σ * c⁻¹) * x.1) := by rw [x.property]
          _ = σ * (c⁻¹ * x.1) := by group
      · have centralizes := (Subgroup.mem_centralizer_singleton_iff).1 z.property
        calc
          (c * z.1)⁻¹ * (c * σ * c⁻¹) * (c * z.1) = z.1⁻¹ * (σ * z.1) := by group
          _ = σ := by rw [← centralizes]; group
    have fibreCard := Nat.card_congr translateFibre
    rw [← fibreCard, Nat.card_eq_fintype_card, Fintype.card_subtype]
  · rw [ite_eq_right isConjugate, Nat.cast_eq_zero, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro x _ conjugates
    exact isConjugate (isConj_iff.mpr ⟨x, by rw [← conjugates]; group⟩)

-- Project zeros · P.M16789 · lines 99–129 · w305324 · adapted
/-- Expand induction, interchange the two finite sums, and apply the character
filter at each candidate conjugator. The surviving subgroup order cancels. -/
theorem cyclicInducedCharacterOrthogonality : cyclicInducedOrthogonality := by
  intro G _ _ σ g
  have : Finite (Subgroup.zpowers σ →* ℂˣ) := complexDualFinite
  let : Fintype (Subgroup.zpowers σ →* ℂˣ) := Fintype.ofFinite _
  have subgroupOrderNonzero : (Nat.card (Subgroup.zpowers σ) : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  have characterFilter (x : G) : ∑ ψ : Subgroup.zpowers σ →* ℂˣ,
      starRingEnd ℂ (ψ ⟨σ, Subgroup.mem_zpowers σ⟩ : ℂ) *
        (if hx : x⁻¹ * g * x ∈ Subgroup.zpowers σ then (ψ ⟨x⁻¹ * g * x, hx⟩ : ℂ) else 0) =
      if x⁻¹ * g * x = σ then (Nat.card (Subgroup.zpowers σ) : ℂ) else 0 := by
    by_cases inCyclicSubgroup : x⁻¹ * g * x ∈ Subgroup.zpowers σ
    · have filterInSubgroup := characterSumDetectsEquality (H := Subgroup.zpowers σ)
        ⟨σ, Subgroup.mem_zpowers σ⟩ ⟨x⁻¹ * g * x, inCyclicSubgroup⟩
      simpa only [dite_eq_left inCyclicSubgroup, finsum_eq_sum_of_fintype, Subtype.ext_iff]
        using filterInSubgroup
    · have notConjugating : x⁻¹ * g * x ≠ σ := fun equality =>
        inCyclicSubgroup (equality ▸ Subgroup.mem_zpowers σ)
      simp only [dite_eq_right inCyclicSubgroup, mul_zero, Finset.sum_const_zero, ite_eq_right notConjugating]
  rw [finsum_eq_sum_of_fintype]
  simp only [inducedCharacter, inducedFunction2]
  simp_rw [Finset.mul_sum, mul_left_comm (starRingEnd ℂ _) ((Nat.card _ : ℂ)⁻¹)]
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum, characterFilter]
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul,
    mul_left_comm, inv_mul_cancel₀ subgroupOrderNonzero, mul_one, conjugatorFibreCardinality]

end CyclicCharacterOrthogonalityTeaching
