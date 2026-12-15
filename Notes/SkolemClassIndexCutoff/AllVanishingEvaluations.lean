import Notes.SkolemClassIndexCutoff.IntegerRootFromConjugateCoefficients
import Notes.SkolemClassIndexCutoff.StatementData
import Mathlib.Tactic.NormNum

/-!
# The branch where every coefficient polynomial vanishes

A nonempty grouped form has a first surviving polynomial. If every
polynomial evaluates to zero at the class index, that index is an
integer root of the first polynomial. The coefficient bound puts it
at most `zeroThreshold N M + 1`. The actual `levelBound A C N M`
contains this allowance plus a nonnegative natural-number term, so
the index cannot have been strictly beyond the level bound.

This does not treat the other branch, where some evaluation is nonzero
and the arithmetic validity estimates for `A` and `C` are used.

Source: [project-03 P.M28172, lines 46–54](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-03/src/P/M28172.lean#L46-L54).
-/

noncomputable section

namespace SkolemZeroTeaching

open SkolemClassIndexCutoffData
open NumberField Polynomial

private theorem rootAllowanceLeLevelBound (A : ℕ → ℕ → ℕ → ℕ) (C : ℕ → ℕ → ℕ)
    (order size : ℕ) : zeroThreshold order size + 1 ≤ levelBound A C order size := by
  unfold levelBound
  -- The part involving A and C only adds a natural-number term here.
  exact add_le_add (Nat.le_add_left _ _) le_rfl

/-- All evaluations vanishing contradicts strict lateness for a nonempty grouped form. -/
theorem allEvaluationsVanishContradictsLateIndex
    (A : ℕ → ℕ → ℕ → ℕ) (C : ℕ → ℕ → ℕ)
    (K : Type) [Field K] [NumberField K]
    (order size count : ℕ) (polynomials : Fin count → K[X])
    (countPositive : 0 < count) (polynomialsNonzero : ∀ i, polynomials i ≠ 0)
    (radiusAtLeastOne : (1 : ℝ) ≤ zeroThreshold order size)
    (coefficientsBounded : ∀ i j, IsIntegralWithHouseBound (zeroThreshold order size) ((polynomials i).coeff j))
    (index : ℕ) (late : levelBound A C order size < index)
    (allEvaluationsVanish : ∀ i, (polynomials i).eval ((index : ℤ) : K) = 0) : False := by
  let first : Fin count := ⟨0, countPositive⟩
  have rootMagnitude : |((index : ℤ) : ℝ)| ≤ (zeroThreshold order size : ℝ) + 1 :=
    integerRootAbsLeOfConjugateCoefficientBound K (zeroThreshold order size) (polynomials first)
      (polynomialsNonzero first) radiusAtLeastOne (coefficientsBounded first)
      (index : ℤ) (allEvaluationsVanish first)
  have realIndexBound : (index : ℝ) ≤ (zeroThreshold order size : ℝ) + 1 := by
    simpa only [Int.cast_natCast, Nat.abs_cast] using rootMagnitude
  have indexBound : index ≤ zeroThreshold order size + 1 := by exact_mod_cast realIndexBound
  exact (not_lt_of_ge (indexBound.trans (rootAllowanceLeLevelBound A C order size))) late

end SkolemZeroTeaching
