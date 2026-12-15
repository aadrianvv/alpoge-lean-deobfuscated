import Notes.CubicDiscriminantBound.CommonAlgebraicDenominator
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.LinearAlgebra.Basis.Defs
import Mathlib.NumberTheory.NumberField.InfinitePlace.Basic

/-!
# Height bound for embedded, scaled generator products

Source: [project-03 P.M36681, lines 251–299](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-03/src/P/M36681.lean#L251-L299),
[304–314](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-03/src/P/M36681.lean#L304-L314), and
[428–445](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-03/src/P/M36681.lean#L428-L445).
At an embedding, every generator has norm at most the padded tuple
maximum. A word of length at most m has norm at most that maximum
raised to m. The common scaling contributes the denominator raised
to m, and height bounds the product of the denominator and the
tuple maximum before raising it to m.
-/

noncomputable section

namespace CubicDiscriminantTeaching

open NumberField Module

variable {F : Type} [Field F] [NumberField F]

omit [NumberField F] in
private theorem infiniteTupleEntryLeNorm (place : InfinitePlace F) {n : ℕ}
    (tuple : Fin n → F) (j : Fin n) : place (tuple j) ≤ infiniteTupleNorm place tuple :=
  le_ciSup (Set.finite_range fun i => place (tuple i)).bddAbove j

omit [NumberField F] in
theorem oneLePaddedInfiniteTupleNorm (place : InfinitePlace F) {n : ℕ} (α : Fin n → F) :
    1 ≤ infiniteTupleNorm place (Fin.cons 1 α : Fin (n + 1) → F) := by
  simpa only [Fin.cons_zero, map_one] using
    infiniteTupleEntryLeNorm place (Fin.cons 1 α : Fin (n + 1) → F) 0

omit [NumberField F] in
theorem infinitePlaceGeneratorLePaddedNorm (place : InfinitePlace F) {n : ℕ}
    (α : Fin n → F) (i : Fin n) :
    place (α i) ≤ infiniteTupleNorm place (Fin.cons 1 α : Fin (n + 1) → F) := by
  simpa only [Fin.cons_succ] using
    infiniteTupleEntryLeNorm place (Fin.cons 1 α : Fin (n + 1) → F) i.succ

/-- All factors are at least 1, including the selected place. Its positive
multiplicity can only increase its contribution. -/
theorem paddedInfiniteNormLeWeightedProduct (chosen : InfinitePlace F) {n : ℕ}
    (α : Fin n → F) :
    infiniteTupleNorm chosen (Fin.cons 1 α : Fin (n + 1) → F) ≤
      ∏ place : InfinitePlace F, infiniteTupleNorm place (Fin.cons 1 α : Fin (n + 1) → F) ^ place.mult := by
  classical
  calc
    _ ≤ infiniteTupleNorm chosen (Fin.cons 1 α : Fin (n + 1) → F) ^ chosen.mult :=
      le_self_pow₀ (oneLePaddedInfiniteTupleNorm chosen α) InfinitePlace.mult_ne_zero
    _ = ∏ place ∈ {chosen},
        infiniteTupleNorm place (Fin.cons 1 α : Fin (n + 1) → F) ^ place.mult := by
      rw [Finset.prod_singleton]
    _ ≤ _ :=
      Finset.prod_le_prod_of_subset_of_one_le₀ (Finset.singleton_subset_iff.mpr (Finset.mem_univ chosen))
        (fun place _ => zero_le_one.trans (one_le_pow₀ (oneLePaddedInfiniteTupleNorm place α)))
        (fun place _ _ => one_le_pow₀ (oneLePaddedInfiniteTupleNorm place α))

theorem oneLeWeightedInfiniteTupleProduct {n : ℕ} (α : Fin n → F) :
    1 ≤ ∏ place : InfinitePlace F,
      infiniteTupleNorm place (Fin.cons 1 α : Fin (n + 1) → F) ^ place.mult :=
  Finset.one_le_prod₀ fun place _ => one_le_pow₀ (oneLePaddedInfiniteTupleNorm place α)

/-- The denominator uses only the finite part of the height; the chosen
embedding maximum uses only the infinite part. -/
theorem denominatorMulEmbeddingMaximumLeHeight (embedding : F →ₐ[ℚ] ℂ) {n : ℕ}
    (α : Fin n → F) :
    (commonAlgebraicDenominator α : ℝ) *
      infiniteTupleNorm (InfinitePlace.mk embedding.toRingHom) (Fin.cons 1 α : Fin (n + 1) → F) ≤
        relativeTupleMultiplicativeHeight (Fin.cons 1 α : Fin (n + 1) → F) := by
  unfold relativeTupleMultiplicativeHeight
  rw [mul_comm (commonAlgebraicDenominator α : ℝ)]
  exact mul_le_mul (paddedInfiniteNormLeWeightedProduct _ α)
    (commonAlgebraicDenominatorLeFiniteProduct α) (Nat.cast_nonneg _)
    (zero_le_one.trans (oneLeWeightedInfiniteTupleProduct α))

theorem oneLePaddedRelativeTupleHeight {n : ℕ} (α : Fin n → F) :
    1 ≤ relativeTupleMultiplicativeHeight (Fin.cons 1 α : Fin (n + 1) → F) := by
  have oneLeFiniteProduct : (1 : ℝ) ≤
      ∏ᶠ place : FinitePlace F, finiteTupleNorm place (Fin.cons 1 α : Fin (n + 1) → F) :=
    (Nat.one_le_cast.mpr (commonAlgebraicDenominatorPos α)).trans
      (commonAlgebraicDenominatorLeFiniteProduct α)
  exact one_le_mul_of_one_le_of_one_le (oneLeWeightedInfiniteTupleProduct α) oneLeFiniteProduct

/-- The norm of the embedded word is bounded by one padded maximum for
each letter. -/
theorem embeddingGeneratorProductNormLeMaximumPower (embedding : F →ₐ[ℚ] ℂ) {n : ℕ}
    (α : Fin n → F) (word : List (Fin n)) :
    ‖embedding (word.map α).prod‖ ≤
      infiniteTupleNorm (InfinitePlace.mk embedding.toRingHom)
        (Fin.cons 1 α : Fin (n + 1) → F) ^ word.length := by
  induction word with
  | nil => simp
  | cons i word previousBound =>
    let place := InfinitePlace.mk embedding.toRingHom
    have entryNorm : ‖embedding (α i)‖ = place (α i) := by
      exact (InfinitePlace.apply embedding.toRingHom (α i)).symm
    have entryBound : ‖embedding (α i)‖ ≤
        infiniteTupleNorm place (Fin.cons 1 α : Fin (n + 1) → F) :=
      entryNorm.le.trans (infinitePlaceGeneratorLePaddedNorm place α i)
    simp only [List.map_cons, List.prod_cons, map_mul, norm_mul, List.length_cons, pow_succ']
    exact mul_le_mul entryBound previousBound (norm_nonneg _)
      (zero_le_one.trans (oneLePaddedInfiniteTupleNorm place α))

/-- The whole basis is scaled by the same power m, even for an individual
word shorter than m. First pad the norm estimate to exponent m and then
combine both factors under the same power. -/
theorem embeddingScaledGeneratorWordNormLeHeightPower (embedding : F →ₐ[ℚ] ℂ) {n m : ℕ}
    (α : Fin n → F) (word : List (Fin n)) (short : word.length ≤ m) :
    ‖embedding ((commonAlgebraicDenominator α : F) ^ m * (word.map α).prod)‖ ≤
      relativeTupleMultiplicativeHeight (Fin.cons 1 α : Fin (n + 1) → F) ^ m := by
  let maximum := infiniteTupleNorm (InfinitePlace.mk embedding.toRingHom)
    (Fin.cons 1 α : Fin (n + 1) → F)
  have maximumGeOne : 1 ≤ maximum := oneLePaddedInfiniteTupleNorm _ α
  have wordBound : ‖embedding (word.map α).prod‖ ≤ maximum ^ m :=
    (embeddingGeneratorProductNormLeMaximumPower embedding α word).trans
      (pow_le_pow_right₀ maximumGeOne short)
  have denominatorNonneg : 0 ≤ (commonAlgebraicDenominator α : ℝ) := Nat.cast_nonneg _
  calc
    _ = (commonAlgebraicDenominator α : ℝ) ^ m * ‖embedding (word.map α).prod‖ := by
      rw [map_mul, map_pow, map_natCast, norm_mul, norm_pow, Complex.norm_natCast]
    _ ≤ (commonAlgebraicDenominator α : ℝ) ^ m * maximum ^ m :=
      mul_le_mul_of_nonneg_left wordBound (pow_nonneg denominatorNonneg m)
    _ = ((commonAlgebraicDenominator α : ℝ) * maximum) ^ m := (mul_pow _ _ _).symm
    _ ≤ _ := pow_le_pow_left₀ (mul_nonneg denominatorNonneg (zero_le_one.trans maximumGeOne))
      (denominatorMulEmbeddingMaximumLeHeight embedding α) m

/-- The entrywise bound for the scaled basis in P.M36681:430–445.
No determinant or discriminant bound is used. -/
theorem embeddingScaledBasisNormLeHeightPower {n m : ℕ} (α : Fin n → F)
    {entries : Set F} (scaledBasis : Basis entries ℚ F)
    (isScaled : ∀ i, scaledBasis i = (commonAlgebraicDenominator α : F) ^ m * (i : F))
    (shortEntries : entries ⊆ {value : F | ∃ word : List (Fin n),
      word.length ≤ m ∧ value = (word.map α).prod}) :
    ∀ (embedding : F →ₐ[ℚ] ℂ) i, ‖embedding (scaledBasis i)‖ ≤
      relativeTupleMultiplicativeHeight (Fin.cons 1 α : Fin (n + 1) → F) ^ m := by
  intro embedding i
  obtain ⟨word, short, entryEqualsWord⟩ := shortEntries i.property
  rw [isScaled i, entryEqualsWord]
  exact embeddingScaledGeneratorWordNormLeHeightPower embedding α word short

end CubicDiscriminantTeaching
