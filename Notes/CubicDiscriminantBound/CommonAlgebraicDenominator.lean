import Notes.CubicDiscriminantBound.FinitePlaceIntegrality
import Notes.CubicDiscriminantBound.StatementData
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

/-!
# A common denominator from finite-place bounds

Source: [project-03 P.M36681, lines 124–249](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-03/src/P/M36681.lean#L124-L249).
The padded tuple contains 1, so its local maximum is a nonzero norm power.
Only finitely many places have nontrivial maxima. Multiply the corresponding
prime-norm powers into one natural number. At each place the designated factor
contracts by enough to cancel the local bound, and the remaining integer
factor cannot increase the finite-place norm.
-/

noncomputable section

namespace CubicDiscriminantTeaching

open NumberField

variable {F : Type} [Field F] [NumberField F]

private theorem finiteTupleNormAttained (place : FinitePlace F) {n : ℕ}
    (tuple : Fin (n + 1) → F) :
    ∃ j, finiteTupleNorm place tuple = place (tuple j) := by
  obtain ⟨j, attained⟩ := exists_eq_ciSup_of_finite (f := fun j => place (tuple j))
  exact ⟨j, attained.symm⟩

private theorem finiteTupleEntryLeNorm (place : FinitePlace F) {n : ℕ}
    (tuple : Fin n → F) (j : Fin n) : place (tuple j) ≤ finiteTupleNorm place tuple :=
  le_ciSup (Set.finite_range fun i => place (tuple i)).bddAbove j

/-- The leading 1 prevents the local maximum from falling below 1. -/
theorem oneLePaddedFiniteTupleNorm (place : FinitePlace F) {n : ℕ} (α : Fin n → F) :
    1 ≤ finiteTupleNorm place (Fin.cons 1 α : Fin (n + 1) → F) := by
  simpa only [Fin.cons_zero, map_one] using
    finiteTupleEntryLeNorm place (Fin.cons 1 α : Fin (n + 1) → F) 0

/-- Each generator is bounded by the local maximum of the padded tuple. -/
theorem finitePlaceGeneratorLePaddedNorm (place : FinitePlace F) {n : ℕ}
    (α : Fin n → F) (i : Fin n) :
    place (α i) ≤ finiteTupleNorm place (Fin.cons 1 α : Fin (n + 1) → F) := by
  simpa only [Fin.cons_succ] using
    finiteTupleEntryLeNorm place (Fin.cons 1 α : Fin (n + 1) → F) i.succ

theorem existsFinitePlaceNormPowerGe (place : FinitePlace F) (bound : ℝ) :
    ∃ exponent : ℕ, bound ≤ (finitePlaceIdealNorm place : ℝ) ^ exponent := by
  obtain ⟨exponent, strictBound⟩ :=
    pow_unbounded_of_one_lt bound (finitePlaceIdealNormRealGtOne place)
  exact ⟨exponent, strictBound.le⟩

/-- The least natural exponent whose norm power covers the padded tuple. -/
def localDenominatorExponent {n : ℕ} (α : Fin n → F) (place : FinitePlace F) : ℕ := by
  classical
  exact Nat.find (existsFinitePlaceNormPowerGe place
    (finiteTupleNorm place (Fin.cons 1 α : Fin (n + 1) → F)))

theorem paddedNormLeLocalDenominatorPower (place : FinitePlace F) {n : ℕ}
    (α : Fin n → F) :
    finiteTupleNorm place (Fin.cons 1 α : Fin (n + 1) → F) ≤
      (finitePlaceIdealNorm place : ℝ) ^ localDenominatorExponent α place :=
  Nat.find_spec (existsFinitePlaceNormPowerGe place _)

theorem powerLtPaddedNormOfLtLocalExponent (place : FinitePlace F) {n : ℕ}
    (α : Fin n → F) {k : ℕ} (earlier : k < localDenominatorExponent α place) :
    (finitePlaceIdealNorm place : ℝ) ^ k <
      finiteTupleNorm place (Fin.cons 1 α : Fin (n + 1) → F) := by
  exact not_le.mp (Nat.find_min _ earlier)

theorem localDenominatorExponentLeOfBound (place : FinitePlace F) {n : ℕ}
    (α : Fin n → F) {k : ℕ}
    (candidateBound : finiteTupleNorm place (Fin.cons 1 α : Fin (n + 1) → F) ≤
      (finitePlaceIdealNorm place : ℝ) ^ k) : localDenominatorExponent α place ≤ k :=
  Nat.find_min' _ candidateBound

/-- No rounding loss: a maximizing nonzero coordinate has value a norm power.
Its integer exponent is nonnegative because the padded maximum is at least 1,
so it is itself a candidate for the least natural exponent. -/
theorem localDenominatorPowerLePaddedNorm (place : FinitePlace F) {n : ℕ}
    (α : Fin n → F) :
    (finitePlaceIdealNorm place : ℝ) ^ localDenominatorExponent α place ≤
      finiteTupleNorm place (Fin.cons 1 α : Fin (n + 1) → F) := by
  have oneLeNorm := oneLePaddedFiniteTupleNorm place α
  obtain ⟨j, maximumAtJ⟩ := finiteTupleNormAttained place (Fin.cons 1 α)
  have entryNonzero : (Fin.cons 1 α : Fin (n + 1) → F) j ≠ 0 := by
    intro entryZero
    rw [maximumAtJ, entryZero, map_zero] at oneLeNorm
    exact not_le_of_gt zero_lt_one oneLeNorm
  obtain ⟨z, entryIsPower⟩ := finitePlaceValueIsNormPower place entryNonzero
  have normIsPower := maximumAtJ.trans entryIsPower
  have normPowerGeOne := oneLeNorm.trans normIsPower.le
  have normGtOne := finitePlaceIdealNormRealGtOne place
  have exponentNonneg : 0 ≤ z :=
    (zpow_le_zpow_iff_right₀ normGtOne).mp (by
      simpa only [zpow_zero] using normPowerGeOne)
  have normIsNaturalPower :
      finiteTupleNorm place (Fin.cons 1 α : Fin (n + 1) → F) =
        (finitePlaceIdealNorm place : ℝ) ^ z.toNat := by
    rw [← zpow_natCast, Int.toNat_of_nonneg exponentNonneg]
    exact normIsPower
  calc
    _ ≤ (finitePlaceIdealNorm place : ℝ) ^ z.toNat :=
      pow_le_pow_right₀ normGtOne.le
        (localDenominatorExponentLeOfBound place α normIsNaturalPower.le)
    _ = _ := normIsNaturalPower.symm

private theorem placesWhereValueExceedsOneFinite (value : F) :
    {place : FinitePlace F | 1 < place value}.Finite := by
  by_cases valueZero : value = 0
  · apply Set.finite_empty.subset
    intro place aboveOne
    have impossible : (1 : ℝ) < 0 := by
      simpa only [Set.mem_ofPred_eq, valueZero, map_zero] using aboveOne
    exact (not_lt_of_ge zero_le_one impossible).elim
  · exact (FinitePlace.hasFiniteMulSupport valueZero).subset (fun _ aboveOne => ne_of_gt aboveOne)

/-- A place in the support must have some original generator with value > 1:
the padding coordinate cannot witness such a value. -/
theorem paddedFiniteTupleNormHasFiniteSupport {n : ℕ} (α : Fin n → F) :
    (Function.mulSupport fun place : FinitePlace F =>
      finiteTupleNorm place (Fin.cons 1 α : Fin (n + 1) → F)).Finite := by
  have exceptionalPlacesFinite :
      (⋃ i : Fin n, {place : FinitePlace F | 1 < place (α i)}).Finite :=
    Set.finite_iUnion fun i => placesWhereValueExceedsOneFinite (α i)
  apply exceptionalPlacesFinite.subset
  intro place inSupport
  have normAboveOne : 1 < finiteTupleNorm place (Fin.cons 1 α : Fin (n + 1) → F) :=
    lt_of_le_of_ne (oneLePaddedFiniteTupleNorm place α) (Ne.symm inSupport)
  obtain ⟨j, maximumAtJ⟩ := finiteTupleNormAttained place (Fin.cons 1 α)
  rw [maximumAtJ] at normAboveOne
  refine Set.mem_iUnion.mpr ?_
  cases j using Fin.cases with
  | zero => simp only [Fin.cons_zero, map_one, lt_self_iff_false] at normAboveOne
  | succ i => exact ⟨i, by simpa only [Set.mem_ofPred_eq, Fin.cons_succ] using normAboveOne⟩

/-- The natural product of the relevant prime-norm powers. -/
def commonAlgebraicDenominator {n : ℕ} (α : Fin n → F) : ℕ :=
  ∏ place ∈ (paddedFiniteTupleNormHasFiniteSupport α).toFinset,
    finitePlaceIdealNorm place ^ localDenominatorExponent α place

theorem commonAlgebraicDenominatorPos {n : ℕ} (α : Fin n → F) :
    0 < commonAlgebraicDenominator α := by
  apply Finset.prod_pos
  intro place _
  exact pow_pos (zero_lt_one.trans (finitePlaceIdealNormGtOne place)) _

/-- The finite-place part of the unnormalized projective height controls
the size of the common denominator. -/
theorem commonAlgebraicDenominatorLeFiniteProduct {n : ℕ} (α : Fin n → F) :
    (commonAlgebraicDenominator α : ℝ) ≤
      ∏ᶠ place : FinitePlace F, finiteTupleNorm place (Fin.cons 1 α : Fin (n + 1) → F) := by
  rw [finprod_eq_prod_of_mulSupport_subset _ (s := (paddedFiniteTupleNormHasFiniteSupport α).toFinset)
    (by simp)]
  simp only [commonAlgebraicDenominator, Nat.cast_prod, Nat.cast_pow]
  apply Finset.prod_le_prod₀
  · intro place _
    exact pow_nonneg (by exact_mod_cast Nat.zero_le (finitePlaceIdealNorm place)) _
  · intro place _
    exact localDenominatorPowerLePaddedNorm place α

private theorem localNormPowerDvdCommonDenominator (place : FinitePlace F) {n : ℕ}
    (α : Fin n → F) :
    finitePlaceIdealNorm place ^ localDenominatorExponent α place ∣
      commonAlgebraicDenominator α := by
  classical
  by_cases member : place ∈ (paddedFiniteTupleNormHasFiniteSupport α).toFinset
  · exact Finset.dvd_prod_of_mem
      (fun other => finitePlaceIdealNorm other ^ localDenominatorExponent α other) member
  · have normOne : finiteTupleNorm place (Fin.cons 1 α : Fin (n + 1) → F) = 1 := by
      simpa only [Set.Finite.mem_toFinset, Function.mem_mulSupport, not_not] using member
    have exponentZero : localDenominatorExponent α place = 0 :=
      Nat.eq_zero_of_le_zero (localDenominatorExponentLeOfBound place α (k := 0)
        (by rw [normOne, pow_zero]))
    rw [exponentZero, pow_zero]
    exact one_dvd _

/-- A natural multiple of the local norm power contracts by at least the
inverse norm power at this place. The residual natural factor is bounded by 1. -/
private theorem finitePlaceCancelsNormPower (place : FinitePlace F) {integer exponent : ℕ}
    (containsLocalFactor : finitePlaceIdealNorm place ^ exponent ∣ integer) :
    place (integer : F) * (finitePlaceIdealNorm place : ℝ) ^ exponent ≤ 1 := by
  obtain ⟨quotient, factorization⟩ := containsLocalFactor
  have normPos : 0 < (finitePlaceIdealNorm place : ℝ) :=
    zero_lt_one.trans (finitePlaceIdealNormRealGtOne place)
  have localFactorBound :
      place (finitePlaceIdealNorm place : F) ^ exponent ≤
        ((finitePlaceIdealNorm place : ℝ)⁻¹) ^ exponent :=
    pow_le_pow_left₀ (apply_nonneg place _) (finitePlaceIdealNormAtMostInverse place) exponent
  have integerBound :
      place (integer : F) ≤ ((finitePlaceIdealNorm place : ℝ)⁻¹) ^ exponent := by
    rw [factorization, Nat.cast_mul, Nat.cast_pow, map_mul, map_pow]
    calc
      _ ≤ place (finitePlaceIdealNorm place : F) ^ exponent * 1 :=
        mul_le_mul_of_nonneg_left (finitePlaceNatCastLeOne place quotient)
          (pow_nonneg (apply_nonneg place _) exponent)
      _ = place (finitePlaceIdealNorm place : F) ^ exponent := mul_one _
      _ ≤ _ := localFactorBound
  calc
    _ ≤ ((finitePlaceIdealNorm place : ℝ)⁻¹) ^ exponent *
        (finitePlaceIdealNorm place : ℝ) ^ exponent :=
      mul_le_mul_of_nonneg_right integerBound (pow_nonneg normPos.le exponent)
    _ = 1 := by rw [inv_pow, inv_mul_cancel₀ (pow_ne_zero _ normPos.ne')]

/-- The chosen global denominator cancels every local tuple bound. -/
theorem commonDenominatorCancelsLocalPower (place : FinitePlace F) {n : ℕ}
    (α : Fin n → F) :
    place (commonAlgebraicDenominator α : F) *
      (finitePlaceIdealNorm place : ℝ) ^ localDenominatorExponent α place ≤ 1 :=
  finitePlaceCancelsNormPower place (localNormPowerDvdCommonDenominator place α)

/-- Multiplying every generator by the same denominator makes it integral. -/
theorem generatorIntegralAfterClearingDenominator {n : ℕ} (α : Fin n → F) (i : Fin n) :
    IsIntegral ℤ ((commonAlgebraicDenominator α : F) * α i) := by
  apply integralOfFinitePlacesLeOne
  intro place
  have generatorBound :=
    (finitePlaceGeneratorLePaddedNorm place α i).trans (paddedNormLeLocalDenominatorPower place α)
  calc
    place ((commonAlgebraicDenominator α : F) * α i) =
        place (commonAlgebraicDenominator α : F) * place (α i) := map_mul place _ _
    _ ≤ place (commonAlgebraicDenominator α : F) *
        (finitePlaceIdealNorm place : ℝ) ^ localDenominatorExponent α place :=
      mul_le_mul_of_nonneg_left generatorBound (apply_nonneg place _)
    _ ≤ 1 := commonDenominatorCancelsLocalPower place α

end CubicDiscriminantTeaching
