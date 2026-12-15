module

public import P.Zeta.P.PrimesAboveIntegersAndGaloisInvariance
public import P.Zeta.R.RationalPrimeNormsAndDiscriminantFiniteness
public import Mathlib.NumberTheory.NumberField.Discriminant.Different
public import Mathlib.RingTheory.Localization.FractionRing

/-!
Project-zeros · P.M81477 · lines 16–70 · adapted.
Project-zeros · P.M98702 · lines 16–77 · adapted.

An unramified prime gives exactly one Frobenius power per prime above it.
Counting by the original Frobenius element then gives the share-weighted
average. The proof does not choose a Frobenius outside the primes above p.
-/

@[expose] public section

namespace UnramifiedFrobeniusAverage

open NumberField IsDedekindDomain
open ZetaTheory ZetaTheory.LocalFactors ZetaTheory.LocalFactors.CharacterMap
open ZetaTheory.LocalFactors.CharacterMap.Chebotarev2
open scoped Classical

variable {M : Type} [Field M] [NumberField M]

/-- Express the action in the residue ring, where iteration is just taking powers. -/
private def ActsByResiduePower (Q : Ideal (𝓞 M)) (g : Gal(M/ℚ)) (n : ℕ) : Prop :=
  ∀ y : 𝓞 M, Ideal.Quotient.mk Q (g • y) = Ideal.Quotient.mk Q y ^ n

-- P.M81477 · lines 30–37 · adapted.
private theorem congruenceIffResiduePower (Q : Ideal (𝓞 M)) (g : Gal(M/ℚ)) (n : ℕ) :
    (∀ y : 𝓞 M, g • y - y ^ n ∈ Q) ↔ ActsByResiduePower Q g n := by
  refine forall_congr' fun y => ?_
  rw [← map_pow, Ideal.Quotient.eq]

private theorem arithmeticFrobeniusIffResiduePower {Q : Ideal (𝓞 M)} {p : ℕ}
    (residueSize : Nat.card (ℤ ⧸ Q.under ℤ) = p) (g : Gal(M/ℚ)) :
    IsArithFrobAt ℤ g Q ↔ ActsByResiduePower Q g p := by
  rw [← congruenceIffResiduePower]
  simp only [AlgHom.IsArithFrobAt, MulSemiringAction.toAlgHom_apply, residueSize]

-- P.M81477 · lines 38–45 · adapted.
private theorem iterateResiduePower {Q : Ideal (𝓞 M)} {σ : Gal(M/ℚ)} {p : ℕ}
    (oneStep : ActsByResiduePower Q σ p) (j : ℕ) :
    ActsByResiduePower Q (σ ^ j) (p ^ j) := by
  induction j with
  | zero =>
      intro y
      simp
  | succ j ih =>
      intro y
      rw [pow_succ' σ, mul_smul, oneStep, ih, pow_succ p, pow_mul]

/-- Two lifts with the same residue action differ by a map acting trivially
on the residue ring. This step does not use unramifiedness. -/
private theorem residueActionOfQuotient {Q : Ideal (𝓞 M)} {a b : Gal(M/ℚ)}
    (same : ∀ y : 𝓞 M, Ideal.Quotient.mk Q (a • y) = Ideal.Quotient.mk Q (b • y))
    (y : 𝓞 M) : Ideal.Quotient.mk Q ((a * b⁻¹) • y) = Ideal.Quotient.mk Q y := by
  simpa only [mul_smul, smul_inv_smul] using same (b⁻¹ • y)

-- P.M81477 · lines 52–70 · adapted. Compose the trivial residue action
-- with one arithmetic Frobenius lift; uniqueness makes the composition equal
-- to the original lift. Fraction-ring extensionality lifts the equality to M.
private theorem identityFromTrivialResidue {Q : Ideal (𝓞 M)}
    [Q.IsPrime] [Algebra.IsUnramifiedAt ℤ Q] {p : ℕ}
    (residueSize : Nat.card (ℤ ⧸ Q.under ℤ) = p)
    {σ : Gal(M/ℚ)} (frobenius : IsArithFrobAt ℤ σ Q)
    (a : Gal(M/ℚ))
    (fixesResidues : ∀ y : 𝓞 M, Ideal.Quotient.mk Q (a • y) = Ideal.Quotient.mk Q y) :
    a = 1 := by
  have frobeniusResidue := (arithmeticFrobeniusIffResiduePower residueSize σ).1 frobenius
  have sameFrobenius : IsArithFrobAt ℤ (a * σ) Q := by
    apply (arithmeticFrobeniusIffResiduePower residueSize (a * σ)).2
    intro y
    rw [mul_smul, fixesResidues, frobeniusResidue]
  have complementNonzero : Q.primeCompl ≤ nonZeroDivisors (𝓞 M) :=
    fun x hx => mem_nonZeroDivisors_of_ne_zero fun eqZero => hx (eqZero ▸ Q.zero_mem)
  have equalIntegralFrobenius :=
    AlgHom.IsArithFrobAt.eq_of_isUnramifiedAt sameFrobenius frobenius complementNonzero
  have fixesIntegers (y : 𝓞 M) : a • y = y := by
    have equality := DFunLike.congr_fun equalIntegralFrobenius (σ⁻¹ • y)
    simpa only [MulSemiringAction.toAlgHom_apply, mul_smul, smul_inv_smul] using equality
  have sameRingHom : a.toRingHom = (1 : Gal(M/ℚ)).toRingHom :=
    IsFractionRing.ringHom_ext (A := 𝓞 M) fun y => congrArg ((↑) : 𝓞 M → M) (fixesIntegers y)
  exact AlgEquiv.ext fun x => DFunLike.congr_fun sameRingHom x

/-- At a prime not dividing the discriminant, the residue p-power congruence
at exponent j characterizes the j-th power of the chosen Frobenius lift. -/
theorem frobeniusPowerUnique [IsGalois ℚ M] {p : ℕ} (prime : p.Prime) (unramified : ¬ (p : ℤ) ∣ discr M)
    {Q : Ideal (𝓞 M)} (above : Q ∈ (Ideal.span {(p : ℤ)}).primesOver (𝓞 M))
    {σ : Gal(M/ℚ)} (frobenius : IsArithFrobAt ℤ σ Q) (j : ℕ) (g : Gal(M/ℚ)) :
    (∀ y : 𝓞 M, g • y - y ^ (p ^ j) ∈ Q) ↔ g = σ ^ j := by
  have primeAbove : Q.IsPrime := above.1
  have primeInQ : ((p : ℤ) : 𝓞 M) ∈ Q := by
    have memContraction : (p : ℤ) ∈ Q.under ℤ := above.2.over ▸ Ideal.mem_span_singleton_self _
    simpa using Ideal.mem_comap.mp memContraction
  have unramifiedAbove : Algebra.IsUnramifiedAt ℤ Q :=
    (NumberField.not_dvd_discr_iff_forall_mem M (𝓞 M) (Nat.prime_iff_prime_int.mp prime)).mp
      unramified Q inferInstance primeInQ
  have residueSize := card_int_quot_under_eq_prime prime above
  have powerResidue : ActsByResiduePower Q (σ ^ j) (p ^ j) :=
    iterateResiduePower ((arithmeticFrobeniusIffResiduePower residueSize σ).1 frobenius) j
  rw [congruenceIffResiduePower]
  refine ⟨fun actsAsPower => ?_, fun equality => equality ▸ powerResidue⟩
  have quotientFixesResidues :=
    residueActionOfQuotient (fun y => (actsAsPower y).trans (powerResidue y).symm)
  exact mul_inv_eq_one.mp
    (identityFromTrivialResidue residueSize frobenius (g * (σ ^ j)⁻¹) quotientFixesResidues)

private abbrev PrimesAbove (v : HeightOneSpectrum (𝓞 ℚ)) (M : Type) [Field M] [NumberField M] :
    Set (Ideal (𝓞 M)) := (Ideal.span {((Ideal.absNorm v.asIdeal : ℕ) : ℤ)}).primesOver (𝓞 M)

-- P.M98702 · lines 21–51 · adapted.
-- The inverse forgets the automorphism; residue uniqueness recovers it.
private noncomputable def primePairEquiv [IsGalois ℚ M]
    (v : HeightOneSpectrum (𝓞 ℚ))
    (unramified : ¬ ((Ideal.absNorm v.asIdeal : ℕ) : ℤ) ∣ discr M)
    (chosen : PrimesAbove v M → Gal(M/ℚ))
    (isFrobenius : ∀ w, IsArithFrobAt ℤ (chosen w) w.val) (j : ℕ) :
    PrimesAbove v M ≃ frobeniusPrimePairs (L := M) v j := by
  have residueSize : Nat.card (𝓞 ℚ ⧸ v.asIdeal) = Ideal.absNorm v.asIdeal := by
    rw [Ideal.absNorm_apply, Submodule.cardQuot_apply]
  have prime := abs_norm_prime_rat v
  let forget (x : frobeniusPrimePairs (L := M) v j) : PrimesAbove v M :=
    ⟨x.val.1, (isPrime_comap_iff_mem_primesOver v x.val.1).1 ⟨x.property.1, x.property.2.1⟩⟩
  refine
    { toFun := fun w => ⟨(w.val, chosen w ^ j), ?_⟩
      invFun := forget
      left_inv := fun _ => rfl
      right_inv := ?_ }
  · obtain ⟨isPrime, liesAbove⟩ := (isPrime_comap_iff_mem_primesOver v w.val).2 w.property
    refine ⟨isPrime, liesAbove, ?_⟩
    change ∀ y : 𝓞 M, (chosen w ^ j) • y - y ^ (Nat.card (𝓞 ℚ ⧸ v.asIdeal) ^ j) ∈ w.val
    rw [residueSize]
    exact (frobeniusPowerUnique prime unramified w.property (isFrobenius w) j _).2 rfl
  · intro x
    let w := forget x
    have residueCongruence := x.property.2.2
    rw [residueSize] at residueCongruence
    have recovered :=
      (frobeniusPowerUnique prime unramified w.property (isFrobenius w) j x.val.2).1
        residueCongruence
    exact Subtype.ext (Prod.ext rfl recovered.symm)

-- P.M98702 · lines 33–38, 52–66 · adapted.
private theorem isFrobeniusIffChosen [IsGalois ℚ M]
    (v : HeightOneSpectrum (𝓞 ℚ))
    (unramified : ¬ ((Ideal.absNorm v.asIdeal : ℕ) : ℤ) ∣ discr M)
    (w : PrimesAbove v M) {chosen : Gal(M/ℚ)} (isFrobenius : IsArithFrobAt ℤ chosen w.val)
    (c : Gal(M/ℚ)) : IsArithFrobAt ℤ c w.val ↔ chosen = c := by
  have prime := abs_norm_prime_rat v
  refine ⟨fun thisIsFrobenius => ?_, fun equality => equality ▸ isFrobenius⟩
  have residueSize := card_int_quot_under_eq_prime prime w.property
  have thisResidue := (arithmeticFrobeniusIffResiduePower residueSize c).1 thisIsFrobenius
  have congruence := (congruenceIffResiduePower w.val c (Ideal.absNorm v.asIdeal)).2 thisResidue
  have uniqueness := frobeniusPowerUnique prime unramified w.property isFrobenius 1 c
  simp only [pow_one] at uniqueness
  exact (uniqueness.1 congruence).symm

/-- The share of a label is its fibre cardinality divided by
the size of the whole prime set. -/
private theorem shareFromPrimeFibre [IsGalois ℚ M]
    (v : HeightOneSpectrum (𝓞 ℚ))
    (unramified : ¬ ((Ideal.absNorm v.asIdeal : ℕ) : ℤ) ∣ discr M)
    [Fintype (PrimesAbove v M)] (chosen : PrimesAbove v M → Gal(M/ℚ))
    (isFrobenius : ∀ w, IsArithFrobAt ℤ (chosen w) w.val) (c : Gal(M/ℚ)) :
    (ZeroEstimates.frobeniusShare M c (Ideal.absNorm v.asIdeal) : ℂ) =
      ((Finset.univ.filter (fun w : PrimesAbove v M => chosen w = c)).card : ℂ) /
        (Fintype.card (PrimesAbove v M) : ℂ) := by
  let p := Ideal.absNorm v.asIdeal
  let rawFibre := {Q : Ideal (𝓞 M) // Q ∈ PrimesAbove v M ∧ IsArithFrobAt ℤ c Q}
  let fibre : Finset (PrimesAbove v M) := Finset.univ.filter (fun w => chosen w = c)
  let e : rawFibre ≃ fibre :=
    { toFun := fun w =>
        ⟨⟨w.val, w.property.1⟩, Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, (isFrobeniusIffChosen v unramified _
            (isFrobenius ⟨w.val, w.property.1⟩) c).1 w.property.2⟩⟩
      invFun := fun w =>
        ⟨w.val.val, w.val.property, (isFrobeniusIffChosen v unramified w.val
          (isFrobenius w.val) c).2 (Finset.mem_filter.mp w.property).2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have cardFibre : Nat.card rawFibre = fibre.card := by
    rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe]
  change ((if p.Prime ∧ ¬ (p : ℤ) ∣ discr M then
    (Nat.card rawFibre : ℝ) / Nat.card (PrimesAbove v M) else 0 : ℝ) : ℂ) = _
  rw [ite_eq_left ⟨abs_norm_prime_rat v, unramified⟩, cardFibre, Nat.card_eq_fintype_card]
  push_cast
  rfl

-- P.M98702 · lines 67–72 · adapted.
private theorem sumByLabelFibre {X G : Type*} [Fintype X] [Fintype G]
    (label : X → G) (value : G → ℂ) :
    (∑ x : X, value (label x)) =
      ∑ c : G, ((Finset.univ.filter (fun x : X => label x = c)).card : ℂ) * value c := by
  classical
  rw [← Finset.sum_fiberwise Finset.univ label (fun x => value (label x))]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Finset.sum_congr rfl (fun x hx => by rw [(Finset.mem_filter.mp hx).2]),
    Finset.sum_const, nsmul_eq_mul]

/-- At an unramified rational prime the power average is the average over the
primes above it, grouped by the original Frobenius element. -/
theorem shareWeightedPowerAverage [IsGalois ℚ M] (φ : Gal(M/ℚ) → ℂ)
    (v : HeightOneSpectrum (𝓞 ℚ))
    (unramified : ¬ ((Ideal.absNorm v.asIdeal : ℕ) : ℤ) ∣ discr M) (j : ℕ) (_positive : 1 ≤ j) :
    ∑ c : Gal(M/ℚ), (ZeroEstimates.frobeniusShare M c (Ideal.absNorm v.asIdeal) : ℂ) * φ (c ^ j) =
      averageFrobeniusValue (K := ℚ) φ v j := by
  classical
  let finitePlaces : Fintype (PrimesAbove v M) := (finite_primes_over_prime (abs_norm_prime_rat v)).fintype
  let chosen (w : PrimesAbove v M) : Gal(M/ℚ) :=
    (exists_arith_frob_at_of_mem_primes_over (abs_norm_prime_rat v) w.property).choose
  have isFrobenius (w : PrimesAbove v M) : IsArithFrobAt ℤ (chosen w) w.val :=
    (exists_arith_frob_at_of_mem_primes_over (abs_norm_prime_rat v) w.property).choose_spec
  let pairs := primePairEquiv v unramified chosen isFrobenius j
  have numerator :
      (∑ᶠ x ∈ frobeniusPrimePairs (L := M) v j, φ x.2) = ∑ w : PrimesAbove v M, φ (chosen w ^ j) := by
    rw [← finsum_set_coe_eq_finsum_mem]
    rw [← finsum_comp_equiv pairs, finsum_eq_sum_of_fintype]
    rfl
  have denominator : (frobeniusPrimePairs (L := M) v j).ncard = Fintype.card (PrimesAbove v M) := by
    rw [← Nat.card_coe_set_eq, Nat.card_congr pairs.symm, Nat.card_eq_fintype_card]
  calc
    _ = ∑ c : Gal(M/ℚ), ((Finset.univ.filter (fun w : PrimesAbove v M => chosen w = c)).card : ℂ) /
        (Fintype.card (PrimesAbove v M) : ℂ) * φ (c ^ j) := by
      exact Finset.sum_congr rfl fun c _ => congrArg (· * φ (c ^ j))
        (shareFromPrimeFibre v unramified chosen isFrobenius c)
    _ = (∑ w : PrimesAbove v M, φ (chosen w ^ j)) / (Fintype.card (PrimesAbove v M) : ℂ) := by
      have weightedCount :
          (∑ w : PrimesAbove v M, φ (chosen w ^ j)) =
            ∑ c : Gal(M/ℚ), ((Finset.univ.filter (fun w : PrimesAbove v M => chosen w = c)).card : ℂ) *
              φ (c ^ j) :=
        sumByLabelFibre chosen (fun c => φ (c ^ j))
      rw [weightedCount, Finset.sum_div]
      exact Finset.sum_congr rfl fun c _ => by ring
    _ = _ := by
      change _ = (∑ᶠ x ∈ frobeniusPrimePairs (L := M) v j, φ x.2) /
        ((frobeniusPrimePairs (L := M) v j).ncard : ℂ)
      rw [numerator, denominator]

end UnramifiedFrobeniusAverage
