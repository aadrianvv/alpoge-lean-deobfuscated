import P.Roth.S.SkolemProblemSpecifications

/-!
# Raising the order in the periodic zero bound

The whole-sequence cutoff is a sum, one term for each possible order.
Its increase from order n to n+1 pays for the one-step shift when the
last coefficient is zero, and dominates the nonzero-last cutoff when
it is not. The period is a factorial of a monotone function of the order,
so the old period divides the new one; after reducing the modulus, we
can remove the same shift from both indices.

Source: [project-03 P.M55575, lines 9–41](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-03/src/P/M55575.lean#L9-L41).
-/

namespace SkolemZeroTeaching

open ArithmeticCore.Roth2.Subspace2

/-- The torsion exponent bound increases with the field-degree bound. -/
theorem torsionBoundNondecreasing {smaller larger : ℕ} (sizeLe : smaller ≤ larger) :
    torsionBound2 smaller ≤ torsionBound2 larger := by
  by_cases smallerZero : smaller = 0
  · subst smaller
    simp [torsionBound2]
  · have smallerPositive : 0 < smaller := Nat.pos_of_ne_zero smallerZero
    have largerPositive : 0 < larger := smallerPositive.trans_le sizeLe
    change (2 * smaller) ^ (smaller + 1) ≤ (2 * larger) ^ (larger + 1)
    calc
      (2 * smaller) ^ (smaller + 1) ≤ (2 * larger) ^ (smaller + 1) :=
        Nat.pow_le_pow_left (Nat.mul_le_mul_left 2 sizeLe) _
      _ ≤ (2 * larger) ^ (larger + 1) :=
        Nat.pow_le_pow_right (Nat.mul_pos (by decide) largerPositive) (Nat.succ_le_succ sizeLe)

private theorem lowerPeriodDvdSuccessorPeriod (order : ℕ) :
    skolemResiduePeriod order ∣ skolemResiduePeriod (order + 1) :=
  Nat.factorial_dvd_factorial (torsionBoundNondecreasing (Nat.factorial_le order.le_succ))

private theorem cutoffAtSuccessorOrder (A : ℕ → ℕ → ℕ → ℕ) (C : ℕ → ℕ → ℕ)
    (order size : ℕ) :
    zeroPeriodicityCutoff A C (order + 1) size =
      zeroPeriodicityCutoff A C order size +
        skolemResiduePeriod (order + 1) * (levelBound A C (order + 1) size + 1) + 1 := by
  unfold zeroPeriodicityCutoff
  rw [Finset.sum_range_succ _ (order + 1)]
  omega

/-- A one-step shift and a nonzero-last criterion imply periodicity at every order. -/
theorem periodicZerosAtEveryOrder : SkolemPeriodicZeroBoundReduction := by
  intro A C shiftAfterDroppingLast periodicWithNonzeroLast order size
  induction order with
  | zero =>
      intro coefficients initial _ _
      refine ⟨Nat.factorial_pos _, ?_⟩
      intro leftIndex rightIndex _ _ _
      simp [reverseStateRecurrenceTerm]
  | succ lowerOrder lowerOrderPeriodic =>
      intro coefficients initial coefficientsBounded initialBounded
      refine ⟨Nat.factorial_pos _, ?_⟩
      have cutoffStep := cutoffAtSuccessorOrder A C lowerOrder size
      by_cases lastZero : coefficients (Fin.last lowerOrder) = 0
      · have tailPeriodic := (lowerOrderPeriodic (fun i => coefficients i.castSucc)
          (fun i => initial i.succ)
          (fun i => coefficientsBounded i.castSucc) (fun i => initialBounded i.succ)).2
        have cutoffPaysForShift :
            zeroPeriodicityCutoff A C lowerOrder size + 1 ≤
              zeroPeriodicityCutoff A C (lowerOrder + 1) size := by omega
        intro leftIndex rightIndex leftLate rightLate sameResidue
        obtain ⟨leftTailIndex, rfl⟩ : ∃ k, leftIndex = k + 1 := ⟨leftIndex - 1, by omega⟩
        obtain ⟨rightTailIndex, rfl⟩ : ∃ k, rightIndex = k + 1 := ⟨rightIndex - 1, by omega⟩
        have sameTailResidue :
            Nat.ModEq (skolemResiduePeriod lowerOrder) leftTailIndex rightTailIndex :=
          Nat.ModEq.add_right_cancel' 1
            (Nat.ModEq.of_dvd (lowerPeriodDvdSuccessorPeriod lowerOrder) sameResidue)
        rw [shiftAfterDroppingLast lowerOrder coefficients initial lastZero leftTailIndex,
          shiftAfterDroppingLast lowerOrder coefficients initial lastZero rightTailIndex]
        exact tailPeriodic leftTailIndex rightTailIndex (by omega) (by omega) sameTailResidue
      · have cutoffPaysForNonzeroLast :
            skolemResiduePeriod (lowerOrder + 1) * (levelBound A C (lowerOrder + 1) size + 1) ≤
              zeroPeriodicityCutoff A C (lowerOrder + 1) size := by omega
        intro leftIndex rightIndex leftLate rightLate sameResidue
        exact periodicWithNonzeroLast lowerOrder size coefficients initial lastZero
          coefficientsBounded initialBounded leftIndex rightIndex
          (cutoffPaysForNonzeroLast.trans_lt leftLate) (cutoffPaysForNonzeroLast.trans_lt rightLate) sameResidue

end SkolemZeroTeaching
