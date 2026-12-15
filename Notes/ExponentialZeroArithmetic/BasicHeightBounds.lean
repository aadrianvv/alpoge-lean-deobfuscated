import P.Roth.L.LinearFormReductionStatements

/-!
# Why the form-height budget is nonnegative

A tuple with a coordinate equal to one has local maximum at least one at
every place. The two products in its relative multiplicative height are
therefore at least one separately. Prepending one gives this witness for
every coefficient tuple, including the empty tuple.

The discriminant and a nonzero coordinate of an integer vector use the
same other fact: a nonzero integer has absolute value at least one.

Source: [project-03 P.M52458, lines 12–46](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-03/src/P/M52458.lean#L12-L46).
-/

noncomputable section

namespace ExponentialZeroArithmeticTeaching

open ArithmeticCore.Roth2.Subspace2
open NumberField

variable {K : Type} [Field K] [NumberField K]

private theorem coordinateLeSup {n : ℕ} (entries : Fin n → ℝ) (index : Fin n) :
    entries index ≤ ⨆ j, entries j :=
  le_ciSup (Finite.bddAbove_range entries) index

private theorem absCastAtLeastOneOfNonzero {a : ℤ} (nonzero : a ≠ 0) :
    1 ≤ |(a : ℝ)| := by
  calc
    (1 : ℝ) ≤ ((|a| : ℤ) : ℝ) := by exact_mod_cast Int.one_le_abs nonzero
    _ = |(a : ℝ)| := Int.cast_abs

/-- A coordinate equal to one supplies a witness in each local supremum. -/
theorem relativeHeightAtLeastOne {n : ℕ} (coefficients : Fin n → K)
    (index : Fin n) (equalsOne : coefficients index = 1) :
    1 ≤ relativeMultiplicativeHeight coefficients := by
  have infiniteFactorAtLeastOne (place : InfinitePlace K) :
      1 ≤ infiniteNorm2 place coefficients := by
    calc
      1 = place (coefficients index) := by rw [equalsOne, map_one]
      _ ≤ infiniteNorm2 place coefficients :=
        coordinateLeSup (fun j => place (coefficients j)) index
  have finiteFactorAtLeastOne (place : FinitePlace K) :
      1 ≤ finiteNorm2 place coefficients := by
    calc
      1 = place (coefficients index) := by rw [equalsOne, map_one]
      _ ≤ finiteNorm2 place coefficients :=
        coordinateLeSup (fun j => place (coefficients j)) index
  have infiniteProductAtLeastOne :
      1 ≤ ∏ place : InfinitePlace K, infiniteNorm2 place coefficients ^ place.mult :=
    Finset.one_le_prod₀ fun place _ => one_le_pow₀ (infiniteFactorAtLeastOne place)
  have finiteProductAtLeastOne :
      1 ≤ ∏ᶠ place : FinitePlace K, finiteNorm2 place coefficients :=
    one_le_finprod finiteFactorAtLeastOne
  exact one_le_mul_of_one_le_of_one_le infiniteProductAtLeastOne finiteProductAtLeastOne

/-- The leading one makes the logarithm nonnegative before degree normalization. -/
theorem paddedFormHeightNonnegative {n : ℕ} (coefficients : Fin n → K) :
    0 ≤ formHeight2 coefficients := by
  let padded : Fin (n + 1) → K := Fin.cons 1 coefficients
  have relativeAtLeastOne : 1 ≤ relativeMultiplicativeHeight padded :=
    relativeHeightAtLeastOne padded 0 (by simp [padded])
  have logarithmNonnegative : 0 ≤ Real.log (relativeMultiplicativeHeight padded) :=
    Real.log_nonneg relativeAtLeastOne
  change 0 ≤ Real.log (relativeMultiplicativeHeight padded) / (Module.finrank ℚ K : ℝ)
  exact div_nonneg logarithmNonnegative (Nat.cast_nonneg _)

/-- The integer field discriminant is nonzero, so its logarithmic contribution is nonnegative. -/
theorem logDiscriminantNonnegative : 0 ≤ Real.log |(discr K : ℝ)| :=
  Real.log_nonneg (absCastAtLeastOneOfNonzero (discr_ne_zero (K := K)))

/-- A nonzero integer coordinate is enough to lower-bound the whole supremum. -/
theorem integerSupNormAtLeastOne {n : ℕ} (entries : Fin n → ℤ)
    (entriesNonzero : entries ≠ 0) : 1 ≤ intSupNorm entries := by
  obtain ⟨index, coordinateNonzero⟩ := Function.ne_iff.mp entriesNonzero
  calc
    1 ≤ |(entries index : ℝ)| := absCastAtLeastOneOfNonzero coordinateNonzero
    _ ≤ intSupNorm entries := coordinateLeSup (fun j => |(entries j : ℝ)|) index

/-- The exact basic lower-bound bundle used in the recurrence exponent estimate. -/
theorem basicHeightBounds : FormHeightAndSupNormLowerBounds := by
  constructor
  · intro F _ _ n coefficients
    refine ⟨paddedFormHeightNonnegative coefficients, ?_⟩
    change 1 + formHeight2 coefficients ≤
      1 + formHeight2 coefficients + Real.log |(discr F : ℝ)|
    exact le_add_of_nonneg_right (logDiscriminantNonnegative (K := F))
  · intro n entries entriesNonzero
    exact integerSupNormAtLeastOne entries entriesNonzero

end ExponentialZeroArithmeticTeaching
