import P.Arithmetic.T.TowerConstantNumericalBounds
import P.Arithmetic.A.AmplificationFactorScaleEstimates
import P.PrimeSelection.U.UniformPrimeSelectionReductions
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
Project 03 · P.M54838:125–164.
One inequality makes the error from the input scale small enough for all
stages. The other fits the product of repeated costs into the amplified
size. First clear the common reciprocal denominator, then do both
comparisons over the naturals. This is a prerequisite for the prime
selection reduction, not a prime selection theorem.
-/

namespace PrimeSelectionErrorTeaching

open ArithmeticCore ArithmeticCore.ConstantTuple2
open ArithmeticCore.ConstantTuple2.Sized2
open ArithmeticCore.PrimeBounds

private def powerBase (k : ℕ) : ℕ := 2 * k + 2

/-- The denominator supplied by the existing formula for the error threshold. -/
private def precisionDenominator (k s : ℕ) : ℕ :=
  960 * k ^ 4 * (k ^ 2 + k) * (12 * k ^ 4) ^ (s - 1)

/-- The factor 15 goes with the additive overhead, independently of
the quartic, quadratic, and iteration factors. -/
private theorem inputOverheadBelow {k s : ℕ} (hk : 1 ≤ k) (hs : s ≤ k) :
    (2 * s + 8) * 15 ≤ powerBase k ^ 4 := by
  have fourLe : 4 ≤ powerBase k := by unfold powerBase; omega
  have linear : 2 * s + 8 ≤ 4 * powerBase k := by unfold powerBase; omega
  have fifteen : 15 ≤ powerBase k ^ 2 :=
    (by decide : 15 ≤ 4 ^ 2).trans (Nat.pow_le_pow_left fourLe 2)
  calc
    (2 * s + 8) * 15 ≤ (4 * powerBase k) * powerBase k ^ 2 :=
      Nat.mul_le_mul linear fifteen
    _ ≤ (powerBase k * powerBase k) * powerBase k ^ 2 :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ fourLe)
    _ = powerBase k ^ 4 := by ring

/-- Pay for the four natural-number factors before comparing reciprocals. -/
private theorem denominatorWeightedFitsInputScale {k s : ℕ} (hk : 1 ≤ k) (hs : s ≤ k) :
    (2 * s + 8) * precisionDenominator k s ≤ inputScale s k := by
  let base := powerBase k
  have basePos : 0 < base := by dsimp [base, powerBase]; omega
  have expandedQuartic : 16 * k ^ 4 + 16 * k ^ 3 + 16 ≤ base ^ 4 :=
    quartic_sum_le_two_mul_add_two_pow_four k
  have quartic : 16 * k ^ 4 ≤ base ^ 4 := by omega
  have quadratic : 4 * (k ^ 2 + k) ≤ base ^ 2 := by dsimp [base, powerBase]; nlinarith
  have iterationBase : 12 * k ^ 4 ≤ base ^ 4 := by omega
  have iteration : (12 * k ^ 4) ^ (s - 1) ≤ base ^ (4 * s) := by
    calc
      _ ≤ (base ^ 4) ^ (s - 1) := Nat.pow_le_pow_left iterationBase _
      _ ≤ (base ^ 4) ^ s := Nat.pow_le_pow_right (Nat.pow_pos basePos) (Nat.sub_le _ _)
      _ = _ := (pow_mul _ _ _).symm
  calc
    (2 * s + 8) * precisionDenominator k s =
        ((2 * s + 8) * 15) * (16 * k ^ 4) * (4 * (k ^ 2 + k)) * (12 * k ^ 4) ^ (s - 1) := by
          unfold precisionDenominator
          ring
    _ ≤ base ^ 4 * base ^ 4 * base ^ 2 * base ^ (4 * s) :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (inputOverheadBelow hk hs) quartic) quadratic) iteration
    _ = base ^ (4 * s + 10) := by
      rw [← pow_add, ← pow_add, ← pow_add]
      congr 1
      omega
    _ ≤ inputScale s k := Nat.pow_le_pow_right basePos (by omega)

/-- The exact input-scale test for the sum of errors over its stages. -/
theorem stageErrorFitsThreshold {k s : ℕ} (hk : 1 ≤ k) (hs : s ≤ k) :
    (2 * s + 8) * (1 / (inputScale s k : ℝ)) ≤ errorThreshold2 k s := by
  have positiveInput : 0 < (inputScale s k : ℝ) := by unfold inputScale; positivity
  have positiveDenominator : 0 < (precisionDenominator k s : ℝ) := by
    have positiveK : 0 < k := hk
    unfold precisionDenominator
    positivity
  have threshold : errorThreshold2 k s = 1 / (precisionDenominator k s : ℝ) :=
    theta_eq_inv_nat k s hk
  rw [threshold, mul_one_div, (div_le_div_iff₀ positiveInput positiveDenominator), one_mul]
  have budget := denominatorWeightedFitsInputScale hk hs
  exact_mod_cast budget

/-- Group the final three additive terms under the same power. The
existing geometric estimate supplies only the denominator term. -/
private theorem groupedTailFits {k s : ℕ} (hk : 1 ≤ k) :
    32 * k ^ 4 + 1 + precisionDenominator k s ≤ powerBase k ^ (4 * s + 12) := by
  let base := powerBase k
  let ceiling := base ^ (4 * s + 11)
  have fourLe : 4 ≤ base := by dsimp [base, powerBase]; omega
  have basePos : 0 < base := by omega
  have expandedQuartic : 16 * k ^ 4 + 16 * k ^ 3 + 16 ≤ base ^ 4 :=
    quartic_sum_le_two_mul_add_two_pow_four k
  have ordinary : 32 * k ^ 4 + 1 ≤ 2 * base ^ 4 := by omega
  have ceilingBigger : base ^ 4 ≤ ceiling :=
    Nat.pow_le_pow_right basePos (by omega : 4 ≤ 4 * s + 11)
  have denominator : precisionDenominator k s ≤ ceiling := geometric_factor_le_pow hk (le_rfl : s ≤ s)
  calc
    32 * k ^ 4 + 1 + precisionDenominator k s ≤ 2 * ceiling + ceiling :=
      Nat.add_le_add (ordinary.trans (Nat.mul_le_mul_left 2 ceilingBigger)) denominator
    _ = 3 * ceiling := by ring
    _ ≤ base * ceiling := Nat.mul_le_mul_right _ (by omega)
    _ = powerBase k ^ (4 * s + 12) := by
      change base * base ^ (4 * s + 11) = base ^ (4 * s + 11 + 1)
      exact (pow_succ' base (4 * s + 11)).symm

/-- Count the repeated factors and the final group of coefficients separately. -/
private theorem attachmentProductFits {k : ℕ} (hk : 1 ≤ k) (a s n : ℕ) :
    (8 * k ^ 4 + 2) ^ s * (32 * k ^ 4 + 1 + precisionDenominator k s) ≤
      AbcCriteria.amplificationFactor a s n k := by
  let base := powerBase k
  have basePos : 0 < base := by dsimp [base, powerBase]; omega
  have expandedQuartic : 16 * k ^ 4 + 16 * k ^ 3 + 16 ≤ base ^ 4 :=
    quartic_sum_le_two_mul_add_two_pow_four k
  have repeatedBase : 8 * k ^ 4 + 2 ≤ base ^ 4 := by omega
  have budgetExponent : 8 * s + 12 ≤ (4 * s + 14) * ((2 * s + 3) * a * n) + 10 * (s + 2) :=
    (show 8 * s + 12 ≤ 10 * (s + 2) by omega).trans (Nat.le_add_left _ _)
  calc
    (8 * k ^ 4 + 2) ^ s * (32 * k ^ 4 + 1 + precisionDenominator k s) ≤
        (base ^ 4) ^ s * base ^ (4 * s + 12) :=
      Nat.mul_le_mul (Nat.pow_le_pow_left repeatedBase s) (groupedTailFits hk)
    _ = base ^ (8 * s + 12) := by
      rw [← pow_mul, ← pow_add]
      congr 1
      omega
    _ ≤ AbcCriteria.amplificationFactor a s n k := Nat.pow_le_pow_right basePos budgetExponent

/-- The exact amplified-size test for attaching the stage coefficients. -/
theorem stageAttachmentFitsAmplification {k : ℕ} (hk : 1 ≤ k) (a s n : ℕ) :
    (8 * (k : ℝ) ^ 4 + 2) ^ s * (32 * k ^ 4 + 1 + 1 / errorThreshold2 k s) ≤
      AbcCriteria.amplificationFactor a s n k := by
  have threshold : errorThreshold2 k s = 1 / (precisionDenominator k s : ℝ) :=
    theta_eq_inv_nat k s hk
  rw [threshold, one_div_one_div]
  exact_mod_cast attachmentProductFits hk a s n

end PrimeSelectionErrorTeaching
