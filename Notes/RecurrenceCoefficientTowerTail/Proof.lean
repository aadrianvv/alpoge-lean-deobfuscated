import P.Arithmetic.E.ExplicitTowerBoundsForAbcConstants
import P.Roth.E.ExplicitHeightGapForNontorsionElements
import P.Roth.Z.ZeroSumProximityAndBoundDefinitions
import Mathlib.Data.Nat.Choose.Bounds

/-!
Project 03 · P.M15024:322–360.
Start with the exact preceding K39 tower estimate. The zero-parameter
K40 coefficient shifts its tower base once. A strict prefix maximum
then bounds all the coefficients used by the recurrence. The height-gap
denominator is much lower in the tower, and the final two terms are
controlled separately. This proves an inequality of natural numbers,
not validity of the underlying exponential zero bound.
-/

namespace RecurrenceCoefficientTowerTeaching

open ArithmeticCore.E.TowerArith
open ArithmeticCore.Roth2.Subspace2

-- Keep the tower predicate folded while elaborating ledger operations.
attribute [local irreducible] ImportedBelow

/-- The prior K39 estimate from the archive, at the same chosen kernel. -/
def Kappa39Envelope (Q : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ {y n d t : ℕ}, 20 ≤ y → n ≤ y → d ≤ y → ImportedBelow 0 y 0 t →
    ImportedBelow 4 y 380 (Q n d t)

private theorem smallNaturalBelow {h y a : ℕ} (aLeBase : a ≤ y) :
    ImportedBelow h y 0 a :=
  tower_bound_of_le_two_pow (aLeBase.trans Nat.lt_two_pow_self.le)

/-- At t=0, K40 evaluates K39 at n.choose 2 + 1, not at zero. -/
theorem zeroParameterBelowTower {Q : ℕ → ℕ → ℕ → ℕ}
    (prior : Kappa39Envelope Q) {y n d : ℕ}
    (room : 20 ≤ y) (orderLe : n ≤ y) (degreeLe : d ≤ y) :
    ImportedBelow 4 y 400 (kappa40_2 Q n d 0) := by
  let parameter := (0 + 1) * (n.choose 2 + 1)
  have binomialBelow : ImportedBelow 0 y 0 (n.choose 2) :=
    tower_bound_of_le_two_pow ((Nat.choose_le_two_pow n 2).trans
      (Nat.pow_le_pow_right two_pos orderLe))
  have oneBelow : ImportedBelow 0 y 0 1 :=
    tower_bound_of_le_two_pow_twenty room 1
  have choosePlusOne : ImportedBelow 0 y 2 (n.choose 2 + 1) := binomialBelow.add oneBelow
  have parameterBelow : ImportedBelow 0 y 10 parameter := by
    simpa [parameter] using (choosePlusOne.mono (by decide : 2 ≤ 10))
  -- A ten-unit input allowance becomes a shift of the base for K39.
  have atShiftedBase : ImportedBelow 4 (y + 10) 380 (Q n d parameter) :=
    prior (y := y + 10) (by omega) (by omega) (by omega) parameterBelow.absorb_shift
  have proximityBelow : ImportedBelow 4 y 390 (Q n d parameter) :=
    atShiftedBase.restore_shift
  have orderBelow : ImportedBelow 4 y 0 n := smallNaturalBelow orderLe
  have twoBelow : ImportedBelow 4 y 0 2 := tower_bound_of_le_two_pow_twenty room 2
  have squareCorrection : ImportedBelow 4 y 4 (2 * n * n) :=
    (twoBelow.mul orderBelow).mul orderBelow
  change ImportedBelow 4 y 400 (Q n d parameter + 2 * n * n)
  exact (proximityBelow.add squareCorrection).mono (by decide : 392 ≤ 400)

private theorem tripleBaseLePowTwo {y : ℕ} (fourLe : 4 ≤ y) : 3 * y ≤ 2 ^ y := by
  induction y, fourLe using Nat.le_induction with
  | base => norm_num
  | succ m hm ih =>
    rw [pow_succ]
    omega

/-- The height-gap denominator uses only the first level of the tower. -/
private theorem heightGapDenominatorBelow {y d : ℕ} (room : 20 ≤ y) (degreeLe : d ≤ y) :
    ImportedBelow 1 y 20 (heightGapDenominator d) := by
  have dBelow : ImportedBelow 0 y 0 d := smallNaturalBelow degreeLe
  have sixPowBelow : ImportedBelow 0 y 0 (6 ^ d) := by
    unfold ImportedBelow
    change 6 ^ d ≤ 2 ^ 2 ^ y
    calc
      6 ^ d ≤ (2 ^ 3 : ℕ) ^ d := Nat.pow_le_pow_left (by decide) d
      _ = 2 ^ (3 * d) := (pow_mul _ _ _).symm
      _ ≤ 2 ^ (2 ^ y) := Nat.pow_le_pow_right (by decide)
        ((Nat.mul_le_mul_left 3 degreeLe).trans (tripleBaseLePowTwo (by omega)))
  have twoLow : ImportedBelow 0 y 0 2 := tower_bound_of_le_two_pow_twenty room 2
  have oneLow : ImportedBelow 0 y 0 1 := tower_bound_of_le_two_pow_twenty room 1
  have innerBase : ImportedBelow 0 y 4 (2 * 6 ^ d + 1) := (twoLow.mul sixPowBelow).add oneLow
  have innerExponent : ImportedBelow 0 y 2 (d + 1) := dBelow.add oneLow
  have innerPower : ImportedBelow 1 y 6 ((2 * 6 ^ d + 1) ^ (d + 1)) :=
    innerBase.up.compare_rescaled_matrices innerExponent
  have twoHere : ImportedBelow 1 y 0 2 := tower_bound_of_le_two_pow_twenty room 2
  have oneHere : ImportedBelow 1 y 0 1 := tower_bound_of_le_two_pow_twenty room 1
  have rootCount : ImportedBelow 1 y 10 (d * (2 * 6 ^ d + 1) ^ (d + 1) + 1) :=
    (dBelow.up.mul innerPower).add oneHere
  change ImportedBelow 1 y 20 (2 * d * (d * (2 * 6 ^ d + 1) ^ (d + 1) + 1))
  exact ((twoHere.mul dBelow.up).mul rootCount).mono (by decide : 12 ≤ 20)

/-- Every term of the strict prefix maximum has the same height-four cap. -/
private theorem prefixMaximumBelow {Q : ℕ → ℕ → ℕ → ℕ}
    (prior : Kappa39Envelope Q) {y n d : ℕ}
    (room : 20 ≤ y) (orderLe : n ≤ y) (degreeLe : d ≤ y) :
    ImportedBelow 4 y 400 (maxConstantUpTo (kappa40_2 Q) n d) := by
  unfold ImportedBelow maxConstantUpTo
  apply Finset.sup_le
  intro smaller inPrefix
  have atSmaller := zeroParameterBelowTower prior room ((Finset.mem_range.mp inPrefix).le.trans orderLe) degreeLe
  unfold ImportedBelow at atSmaller
  exact atSmaller

/-- Assemble the linear term and the squared term in the original zero bound. -/
theorem recurrenceCoefficientBelowTower {Q : ℕ → ℕ → ℕ → ℕ}
    (prior : Kappa39Envelope Q) {y n d : ℕ} {e : ℕ}
    (room : 20 ≤ y) (orderLe : n ≤ y) (exponentLe : e ≤ y) (degreeLe : d ≤ y) :
    ImportedBelow 4 y 420
      (exponentialZeroBoundConstant (kappa40_2 Q) heightGapDenominator n e d) := by
  have denominator : ImportedBelow 4 y 20 (heightGapDenominator d) :=
    (heightGapDenominatorBelow room degreeLe).up.up.up
  have prefixBound : ImportedBelow 4 y 400 (maxConstantUpTo (kappa40_2 Q) n d) :=
    prefixMaximumBelow prior room orderLe degreeLe
  have orderBelow : ImportedBelow 4 y 0 n := smallNaturalBelow orderLe
  have exponentBelow : ImportedBelow 4 y 0 e := smallNaturalBelow exponentLe
  have oneBelow : ImportedBelow 4 y 0 1 := tower_bound_of_le_two_pow_twenty room 1
  have twoBelow : ImportedBelow 4 y 0 2 := tower_bound_of_le_two_pow_twenty room 2
  let factor := 2 * (n ^ 2 + 2)
  have factorBelow : ImportedBelow 4 y 6 factor :=
    twoBelow.mul ((orderBelow.pow 2).add twoBelow)
  have coefficientCount : ImportedBelow 4 y 4 (n + 1 + n * e) :=
    (orderBelow.add oneBelow).add (orderBelow.mul exponentBelow)
  have linearTerm : ImportedBelow 4 y 404
      (2 * heightGapDenominator d * (factor * (n + 1 + n * e) + maxConstantUpTo (kappa40_2 Q) n d)) :=
    (twoBelow.mul denominator).mul ((factorBelow.mul coefficientCount).add prefixBound)
  have squaredTerm : ImportedBelow 4 y 24
      ((heightGapDenominator d * (factor * n * e)) ^ 2) :=
    (denominator.mul ((factorBelow.mul orderBelow).mul exponentBelow)).pow 2
  change ImportedBelow 4 y 420
    (2 * heightGapDenominator d * (factor * (n + 1 + n * e) + maxConstantUpTo (kappa40_2 Q) n d) +
      (heightGapDenominator d * (factor * n * e)) ^ 2)
  exact (linearTerm.add squaredTerm).mono (by decide : 406 ≤ 420)

/-- The base choice contributes 20 and the coefficient ledger contributes 420. -/
theorem recurrenceCoefficientLeExplicitTower {Q : ℕ → ℕ → ℕ → ℕ}
    (prior : Kappa39Envelope Q) (n e d : ℕ) :
    exponentialZeroBoundConstant (kappa40_2 Q) heightGapDenominator n e d ≤
      2 ^ 2 ^ StatementData.expTower 4 (n + e + d + 440) := by
  let base := n + e + d + 20
  have coefficient := recurrenceCoefficientBelowTower prior (y := base) (n := n) (e := e) (d := d)
    (by dsimp [base]; omega) (by dsimp [base]; omega) (by dsimp [base]; omega) (by dsimp [base]; omega)
  rw [show n + e + d + 440 = base + 420 by dsimp [base]]
  unfold ImportedBelow at coefficient
  exact coefficient

end RecurrenceCoefficientTowerTeaching
