import Notes.CubicDiscriminantBound.CommonAlgebraicDenominator
import Notes.CubicDiscriminantBound.ShortGeneratorProducts
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.LinearAlgebra.Basis.SMul
import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic

/-!
# Clear every entry of a short-generator-product basis

Source: [project-03 P.M36681:316–326](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-03/src/P/M36681.lean#L316-L326) and
[417–427](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-03/src/P/M36681.lean#L417-L427).

Each cleared letter D * α i is integral. A word with r letters therefore
becomes integral after multiplication by D^r. To put every word under
the same scaling D^m, multiply by the unused integral power D^(m-r).
The rational scalar D^m is a unit, so the common scaling keeps a basis.
-/

noncomputable section

namespace CubicDiscriminantTeaching

open NumberField Module

variable {F : Type} [Field F] [NumberField F]

/-- First multiply already-cleared letters, without any powers in the induction. -/
private theorem productOfClearedGeneratorLettersIntegral {n : ℕ} (α : Fin n → F)
    (word : List (Fin n)) :
    IsIntegral ℤ ((word.map fun i => (commonAlgebraicDenominator α : F) * α i).prod) := by
  induction word with
  | nil => simpa only [List.map_nil, List.prod_nil] using (isIntegral_one : IsIntegral ℤ (1 : F))
  | cons i tail tailIntegral =>
    simpa only [List.map_cons, List.prod_cons] using
      (generatorIntegralAfterClearingDenominator α i).mul tailIntegral

/-- Each letter contributes exactly one power of the common denominator. -/
theorem generatorWordIntegralAfterLengthScaling {n : ℕ} (α : Fin n → F) (word : List (Fin n)) :
    IsIntegral ℤ ((commonAlgebraicDenominator α : F) ^ word.length * (word.map α).prod) := by
  simpa only [List.prod_map_mul, List.map_const', List.prod_replicate] using
    productOfClearedGeneratorLettersIntegral α word

/-- Use the same length budget for all words. The additional factor is a
power of a natural number, hence integral. -/
theorem shortGeneratorProductIntegralAfterCommonScaling {n m : ℕ} (α : Fin n → F) {value : F}
    (isShort : value ∈ generatorProductsUpTo α m) :
    IsIntegral ℤ ((commonAlgebraicDenominator α : F) ^ m * value) := by
  obtain ⟨word, lengthLe, rfl⟩ := isShort
  have splitScaling :
      (commonAlgebraicDenominator α : F) ^ m * (word.map α).prod =
        (commonAlgebraicDenominator α : F) ^ (m - word.length) *
          ((commonAlgebraicDenominator α : F) ^ word.length * (word.map α).prod) := by
    rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel lengthLe]
  rw [splitScaling]
  exact ((isIntegral_natCast _).pow _).mul (generatorWordIntegralAfterLengthScaling α word)

/-- The common rational scaling is nonzero even for the empty word budget. -/
theorem commonDenominatorRatPowerNeZero {n : ℕ} (α : Fin n → F) (m : ℕ) :
    (commonAlgebraicDenominator α : ℚ) ^ m ≠ 0 :=
  pow_ne_zero m (Nat.cast_ne_zero.mpr (commonAlgebraicDenominatorPos α).ne')

/-- Multiply every basis vector by the same rational unit. -/
def scaleBasisByCommonDenominator {n : ℕ} (α : Fin n → F) (m : ℕ)
    {ι : Type} (basis : Basis ι ℚ F) : Basis ι ℚ F :=
  basis.isUnitSMul (w := fun _ => (commonAlgebraicDenominator α : ℚ) ^ m)
    (fun _ => (commonDenominatorRatPowerNeZero α m).isUnit)

theorem scaleBasisByCommonDenominatorApply {n : ℕ} (α : Fin n → F) (m : ℕ)
    {ι : Type} (basis : Basis ι ℚ F) (i : ι) :
    scaleBasisByCommonDenominator α m basis i =
      (commonAlgebraicDenominator α : F) ^ m * basis i := by
  rw [scaleBasisByCommonDenominator, Basis.isUnitSMul_apply, Algebra.smul_def, map_pow, map_natCast]

/-- The selected unscaled basis is indexed by the chosen field elements.
This is the same coordinate identity used in the embedding estimate. -/
theorem scaleShortGeneratorBasisApply {n : ℕ} (α : Fin n → F) (m : ℕ)
    {entries : Set F} (basis : Basis entries ℚ F) (basisIsInclusion : ∀ i, basis i = (i : F)) :
    ∀ i, scaleBasisByCommonDenominator α m basis i =
      (commonAlgebraicDenominator α : F) ^ m * (i : F) := by
  intro i
  rw [scaleBasisByCommonDenominatorApply, basisIsInclusion i]

/-- The commonly scaled basis has integral entries. This does not claim
that it is a basis of the ring of integers over ℤ. -/
theorem scaledShortGeneratorBasisIntegral {n : ℕ} (α : Fin n → F) (m : ℕ)
    {entries : Set F} (basis : Basis entries ℚ F) (basisIsInclusion : ∀ i, basis i = (i : F))
    (shortEntries : entries ⊆ generatorProductsUpTo α m) :
    ∀ i, IsIntegral ℤ (scaleBasisByCommonDenominator α m basis i) := by
  intro i
  rw [scaleShortGeneratorBasisApply α m basis basisIsInclusion i]
  exact shortGeneratorProductIntegralAfterCommonScaling α (shortEntries i.property)

end CubicDiscriminantTeaching
