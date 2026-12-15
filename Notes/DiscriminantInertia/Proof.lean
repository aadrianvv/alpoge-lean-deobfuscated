module

public import Mathlib.NumberTheory.NumberField.Discriminant.Different
public import P.Consequences.S.SerreUniformityReductionStatements
public import P.Consequences.I.InertiaAndRamificationIndex
public import P.Consequences.E.EmbeddingRealizingPrescribedPrime
public import P.Consequences.R.RelativeRamificationUnderEmbedding
public import P.Consequences.P.PositiveAbsoluteRamificationIndex

@[expose] public section

/-!
Project 04, P.M73005 and P.M66010 (adapted). A prime dividing the
discriminant yields a ramified prime of the source field. Its
uniformizer, embedded in a Galois field, has an order that is not
divisible by the full ramification index. Inertia therefore moves it.
-/

namespace DiscriminantInertiaTeaching

open StatementData IsDedekindDomain NumberField
open ArithmeticResults (LiesAbovePrime2 relativeRamificationIndex projectiveVanishingOrder
  inertia_of_ramification_nondivisibility)
open ArithmeticResults.DegreeTheory (ramifiedInertiaWitness exists_embedding_realizing_prime
  relative_ramification_order_map relative_ramification_index_pos)

-- Project 04 · P.M73005 · lines 11–16 · adapted
private theorem rationalIntegerPrimeIsUnramified (q : Ideal (𝓞 ℚ)) [q.IsPrime] :
    Algebra.IsUnramifiedAt ℤ q := by
  have integersSurject : Function.Surjective (Algebra.ofId ℤ (𝓞 ℚ)) := by
    intro x
    refine ⟨Rat.ringOfIntegersEquiv x, Rat.ringOfIntegersEquiv.injective ?_⟩
    simp
  have : Algebra.FormallyUnramified ℤ (𝓞 ℚ) :=
    Algebra.FormallyUnramified.of_surjective _ integersSurject
  exact Algebra.FormallyUnramified.comp ℤ (𝓞 ℚ) (Localization.AtPrime q)

-- Project 04 · P.M73005 · lines 18–40 · w138119 · adapted
/-- A discriminant divisor has a prime above it with index greater than one. -/
theorem discriminantDivisorHasRamifiedPrime {F : Type} [Field F] [NumberField F] {ℓ : ℕ}
    (prime : ℓ.Prime) (dividesDiscriminant : (ℓ : ℤ) ∣ discr F) :
    ∃ P : HeightOneSpectrum (𝓞 F), (ℓ : 𝓞 F) ∈ P.asIdeal ∧
      1 < P.asIdeal.ramificationIdx (𝓞 ℚ) := by
  have integerPrime : Prime (ℓ : ℤ) := Nat.prime_iff_prime_int.mp prime
  -- If every prime containing ℓ were unramified, ℓ would not divide the discriminant.
  have notAllUnramified : ¬ ∀ (P : Ideal (𝓞 F)) (_ : P.IsPrime), ((ℓ : ℤ) : 𝓞 F) ∈ P →
      Algebra.IsUnramifiedAt ℤ P :=
    fun allUnramified =>
      (not_dvd_discr_iff_forall_mem F (𝓞 F) integerPrime).mpr allUnramified dividesDiscriminant
  push Not at notAllUnramified
  obtain ⟨P, primeP, containsPrime, ramifiedP⟩ := notAllUnramified
  have primeMem : (ℓ : 𝓞 F) ∈ P := by simpa using containsPrime
  have nonzeroP : P ≠ ⊥ := by
    intro zeroIdeal
    rw [zeroIdeal, Ideal.mem_bot, Nat.cast_eq_zero] at primeMem
    exact prime.ne_zero primeMem
  have indexNotOne : P.ramificationIdx ℤ ≠ 1 :=
    fun one => ramifiedP (Ideal.ramificationIdx_eq_one_iff.mp one)
  have indexPositive : 0 < P.ramificationIdx ℤ := Ideal.ramificationIdx_pos (q := P) (R := ℤ)
  have ramifiesOverIntegers : 1 < P.ramificationIdx ℤ := by omega

  -- The intervening ring 𝓞 ℚ has index one over ℤ.
  let q := P.under (𝓞 ℚ)
  have : Algebra.IsUnramifiedAt ℤ q := rationalIntegerPrimeIsUnramified q
  have intermediateIndex : q.ramificationIdx ℤ = 1 := Ideal.ramificationIdx_eq_one q ℤ
  have sameIndex := Ideal.ramificationIdx_tower (R := ℤ) q P
  rw [intermediateIndex, one_mul] at sameIndex
  exact ⟨⟨P, primeP, nonzeroP⟩, primeMem, sameIndex ▸ ramifiesOverIntegers⟩

-- Project 04 · P.M66010 · lines 24–35 · adapted
/-- At the embedded uniformizer, divisibility by the full index would
    make the index of the source prime an integer unit. -/
private theorem notDvdOrderOfUniformizer {wholeIndex sourceIndex : ℕ} {order : ℤ}
    (wholePositive : 0 < wholeIndex) (sourceRamifies : 1 < sourceIndex)
    (uniformizerBalance : (wholeIndex : ℤ) = (sourceIndex : ℤ) * order) :
    ¬ (wholeIndex : ℤ) ∣ order := by
  rintro ⟨multiple, orderIsMultiple⟩
  have canCancel : (wholeIndex : ℤ) ≠ 0 := by exact_mod_cast wholePositive.ne'
  have cancelEquality : (wholeIndex : ℤ) * 1 =
      (wholeIndex : ℤ) * ((sourceIndex : ℤ) * multiple) := calc
    _ = (wholeIndex : ℤ) := mul_one _
    _ = (sourceIndex : ℤ) * order := uniformizerBalance
    _ = _ := by rw [orderIsMultiple]; ring
  have indexTimesMultiple : (sourceIndex : ℤ) * multiple = 1 :=
    (mul_left_cancel₀ canCancel cancelEquality).symm
  have sourceIndexOne : (sourceIndex : ℤ) = 1 :=
    Int.eq_one_of_mul_eq_one_right (by positivity) indexTimesMultiple
  exact (ne_of_gt sourceRamifies) (by exact_mod_cast sourceIndexOne)

-- Project 04 · P.M66010 · lines 15–40 · w996765 · adapted
/-- Above the prescribed rational prime, some inertia element moves an embedding. -/
theorem inertiaMovesEmbeddingAtDiscriminantDivisor : ramifiedInertiaWitness := by
  intro F L _ _ _ _ _ ℓ w someEmbedding prime dividesDiscriminant wAbovePrime
  obtain ⟨P, primeMem, sourceRamifies⟩ := discriminantDivisorHasRamifiedPrime prime dividesDiscriminant
  obtain ⟨embedding, realizesPrime⟩ :=
    exists_embedding_realizing_prime prime w wAbovePrime someEmbedding P primeMem
  obtain ⟨π, uniformizer⟩ := P.valuation_exists_uniformizer' F
  have sourceOrderOne : projectiveVanishingOrder P (π : F) = 1 := by
    simp [projectiveVanishingOrder, uniformizer]
  have uniformizerBalance :
      (relativeRamificationIndex (F := ℚ) w : ℤ) =
        (P.asIdeal.ramificationIdx (𝓞 ℚ) : ℤ) * projectiveVanishingOrder w (embedding π) := by
    simpa only [sourceOrderOne, mul_one] using relative_ramification_order_map embedding w P realizesPrime (π : F)
  have orderNotDivisible := notDvdOrderOfUniformizer
    (relative_ramification_index_pos w) sourceRamifies uniformizerBalance

  let below : HeightOneSpectrum (𝓞 ℚ) :=
    ⟨w.asIdeal.under (𝓞 ℚ), inferInstance, Ideal.IsIntegral.under_ne_bot (𝓞 ℚ) w.ne_bot⟩
  have liesAbove : LiesAbovePrime2 w below := rfl
  obtain ⟨σ, inInertia, movesUniformizer⟩ :=
    inertia_of_ramification_nondivisibility liesAbove (embedding π) orderNotDivisible
  exact ⟨σ, embedding, inInertia, fun agrees => movesUniformizer (RingHom.congr_fun agrees π)⟩

end DiscriminantInertiaTeaching
