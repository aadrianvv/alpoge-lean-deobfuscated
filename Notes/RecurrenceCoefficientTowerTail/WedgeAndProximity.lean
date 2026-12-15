import P.Arithmetic.E.ExplicitTowerBoundsForAbcConstants
import P.Roth.S.SubspaceAndUnitEquationBoundAssembly
import P.Roth.E.ExplicitConstantDefinitions
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.Linarith

/-!
Project 03 · P.M15024:260–320.
At the prescribed five-input arithmetic kernel, put every binomial-index
summand in the same tower by shifting the bottom entry by 20. Counting
those summands costs only two more units. The wedge's other factors live
at height zero, and so do the two inputs and outer factors used at K39.
The previous K30 numerical bound is explicit; no arithmetic validity is
claimed here.
-/

namespace FixedProximityTowerTeaching

open ArithmeticCore.E.TowerArith ArithmeticCore.Roth2.Subspace2
open scoped BigOperators

attribute [local irreducible] ImportedBelow

/-- All five inputs to the earlier numerical K30 estimate stay at height zero. -/
def Kappa30Envelope (kernel : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ {y N q d t u : ℕ}, 20 ≤ y → ImportedBelow 0 y 0 N → ImportedBelow 0 y 0 q →
    ImportedBelow 0 y 0 d → ImportedBelow 0 y 0 t → ImportedBelow 0 y 0 u →
    ImportedBelow 4 y 340 (kernel N q d t u)

private theorem smallNaturalBelow {h y a : ℕ} (aLeBase : a ≤ y) :
    ImportedBelow h y 0 a :=
  tower_bound_of_le_two_pow (aLeBase.trans Nat.lt_two_pow_self.le)

private theorem squareAtMostPowerTwo {y : ℕ} (room : 4 ≤ y) : y * y ≤ 2 ^ y := by
  induction y, room using Nat.le_induction with
  | base => decide
  | succ m hm inherited =>
    rw [pow_succ]
    nlinarith

/-- If the base is at most `y+1` and the exponent at most `y`, even their
power fits below the height-zero tower with no additional allowance. -/
private theorem smallPowerBelow {y a b : ℕ} (room : 20 ≤ y)
    (baseLe : a ≤ y + 1) (powerLe : b ≤ y) :
    ImportedBelow 0 y 0 (a ^ b) := by
  unfold ImportedBelow
  change a ^ b ≤ 2 ^ 2 ^ y
  have baseAtPower : a ≤ 2 ^ y := baseLe.trans (Nat.succ_le_of_lt Nat.lt_two_pow_self)
  calc
    a ^ b ≤ (2 ^ y) ^ b := Nat.pow_le_pow_left baseAtPower _
    _ ≤ (2 ^ y) ^ y := Nat.pow_le_pow_right (Nat.two_pow_pos _) powerLe
    _ = 2 ^ (y * y) := (pow_mul _ _ _).symm
    _ ≤ 2 ^ 2 ^ y := Nat.pow_le_pow_right (by decide) (squareAtMostPowerTwo (by omega))

private theorem pairedSizeBelow {y n : ℕ} (room : 20 ≤ y) (orderLe : n ≤ y) :
    ImportedBelow 0 y 10 (n + (n + 1) + 1) := by
  have below := smallNaturalBelow (h := 0) orderLe
  have one := tower_bound_of_le_two_pow_twenty (h := 0) room 1
  exact ((below.add (below.add one)).add one).mono (by decide : 6 ≤ 10)

private theorem minimaConstantBelow {y n d : ℕ} (room : 20 ≤ y)
    (orderLe : n ≤ y) (degreeLe : d ≤ y) :
    ImportedBelow 0 y 12 (secondMinkowskiConstant n (n + 1) d) := by
  have size := smallNaturalBelow (h := 0) orderLe
  have degree := smallNaturalBelow (h := 0) degreeLe
  have companion := smallPowerBelow room (show n + 1 ≤ y + 1 by omega) orderLe
  have one := tower_bound_of_le_two_pow_twenty (h := 0) room 1
  have two := tower_bound_of_le_two_pow_twenty (h := 0) room 2
  have six := tower_bound_of_le_two_pow_twenty (h := 0) room 6
  have squareSizes := ((size.add one).pow 2).mul ((degree.add one).pow 2)
  have composition := (companion.add degree).add two
  exact (six.mul (squareSizes.mul composition)).mono (by decide : 10 ≤ 12)

private def wedgeInput (n s : ℕ) : ℕ := 2 * (n + (n + 1) + 1) * (s + 1) - 1

/-- Use one common shifted bottom `y+20` for all five inputs and all
binomial indices. The height-four allowance 340 becomes 360. -/
private theorem wedgeSummandBelow {kernel : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ}
    (prior : Kappa30Envelope kernel) {y n d s u : ℕ}
    (room : 20 ≤ y) (orderLe : n ≤ y) (degreeLe : d ≤ y)
    (slack : ImportedBelow 0 y 10 s) (volume : ImportedBelow 0 y 20 u)
    (k : ℕ) : ImportedBelow 4 y 360 (kernel (n.choose k) ((n + 1) ^ n) d (wedgeInput n s) u) := by
  have chooseBound : ImportedBelow 0 y 0 (n.choose k) :=
    tower_bound_of_le_two_pow ((Nat.choose_le_two_pow n k).trans (Nat.pow_le_pow_right two_pos orderLe))
  have companion := smallPowerBelow room (show n + 1 ≤ y + 1 by omega) orderLe
  have degree := smallNaturalBelow (h := 0) degreeLe
  have one := tower_bound_of_le_two_pow_twenty (h := 0) room 1
  have two := tower_bound_of_le_two_pow_twenty (h := 0) room 2
  have rawInput := (two.mul (pairedSizeBelow room orderLe)).mul (slack.add one)
  have widenedInput : ImportedBelow 0 y 20 (wedgeInput n s) :=
    (rawInput.of_le2 (Nat.sub_le _ _)).mono (by decide : 14 ≤ 20)
  have atCommonBase : ImportedBelow 4 (y + 20) 340
      (kernel (n.choose k) ((n + 1) ^ n) d (wedgeInput n s) u) :=
    prior (by omega)
      (chooseBound.mono (by decide : 0 ≤ 20)).absorb_shift
      (companion.mono (by decide : 0 ≤ 20)).absorb_shift
      (degree.mono (by decide : 0 ≤ 20)).absorb_shift widenedInput.absorb_shift volume.absorb_shift
  exact atCommonBase.restore_shift

/-- The sum runs over the strict prefix `k<n`; even an empty prefix fits. -/
private theorem wedgeSumBelow {kernel : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ}
    (prior : Kappa30Envelope kernel) {y n d s u : ℕ}
    (room : 20 ≤ y) (orderLe : n ≤ y) (degreeLe : d ≤ y)
    (slack : ImportedBelow 0 y 10 s) (volume : ImportedBelow 0 y 20 u) :
    ImportedBelow 4 y 362
      (∑ k ∈ Finset.range n, kernel (n.choose k) ((n + 1) ^ n) d (wedgeInput n s) u) := by
  let commonCap : ℕ := 2 ^ 2 ^ StatementData.expTower 4 (y + 360)
  have counted :
      (∑ k ∈ Finset.range n, kernel (n.choose k) ((n + 1) ^ n) d (wedgeInput n s) u) ≤
        n * commonCap := by
    calc
      _ ≤ (Finset.range n).card • commonCap :=
        Finset.sum_le_card_nsmul (Finset.range n) _ _ fun k _ => by
          have entry := wedgeSummandBelow prior room orderLe degreeLe slack volume k
          unfold ImportedBelow at entry
          exact entry
      _ = _ := by rw [Finset.card_range, Nat.nsmul_eq_mul]
  have capBelow : ImportedBelow 4 y 360 commonCap := by unfold ImportedBelow; exact le_rfl
  exact ((smallNaturalBelow (h := 4) orderLe).mul capBelow).of_le2 counted

/-- The wedge multiplies a height-zero prefactor by one plus the
binomial-index sum; the original height-four budget is 370. -/
theorem wedgeCoefficientBelowTower {kernel : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ}
    (prior : Kappa30Envelope kernel) {y n d s u : ℕ}
    (room : 20 ≤ y) (orderLe : n ≤ y) (degreeLe : d ≤ y)
    (slack : ImportedBelow 0 y 10 s) (volume : ImportedBelow 0 y 20 u) :
    ImportedBelow 4 y 370
      (wedgeHeightBoundConstant kernel secondMinkowskiConstant
        (reducedBasisConstant integralApproximationDegreeFactor) n (n + 1) d s u) := by
  have size := smallNaturalBelow (h := 0) orderLe
  have degree := smallNaturalBelow (h := 0) degreeLe
  have one := tower_bound_of_le_two_pow_twenty (h := 0) room 1
  have two := tower_bound_of_le_two_pow_twenty (h := 0) room 2
  have oneHigh := tower_bound_of_le_two_pow_twenty (h := 4) room 1
  have twoPower := smallPowerBelow room (show 2 ≤ y + 1 by omega) orderLe
  have approximation :=
    size.mul ((two.mul degree).mul (degree.add one))
  have basis : ImportedBelow 0 y 10 (reducedBasisConstant integralApproximationDegreeFactor n (n + 1) d) :=
    (((twoPower.mul size).add (size.pow 2)).add approximation).mono (by decide : 8 ≤ 10)
  have factorial : ImportedBelow 0 y 0 n.factorial :=
    (smallPowerBelow room (orderLe.trans (Nat.le_succ y)) orderLe).of_le2 (Nat.factorial_le_pow n)
  have pairSquare := ((size.add (size.add one)).add two).pow 2
  have starting := ((minimaConstantBelow room orderLe degreeLe).add basis).add one
  have prefactor := (((starting.mul pairSquare).mul (degree.add one)).mul (factorial.add one)).mul (slack.add one)
  have mainSum := wedgeSumBelow prior room orderLe degreeLe slack volume
  exact (prefactor.up.up.up.up.mul (oneHigh.add mainSum)).mono (by decide : 366 ≤ 370)

private def proximitySlack (n t : ℕ) : ℕ := n ^ 2 * (t + 1) - 1

private def proximityVolume (n t : ℕ) : ℕ :=
  2 * (n + 1) ^ n * n ^ 2 * (n + (n + 1) + 1) * (t + 1) - 1

/-- Feed the wedge bound its two transformed inputs and finish K39 at
the original allowance 380. No positivity of `n` is needed for either
natural-number subtraction. -/
theorem proximityCoefficientBelowTower {kernel : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ}
    (prior : Kappa30Envelope kernel) {y n d t : ℕ}
    (room : 20 ≤ y) (orderLe : n ≤ y) (degreeLe : d ≤ y)
    (exponentBound : ImportedBelow 0 y 0 t) :
    ImportedBelow 4 y 380
      (importedKappa39 kernel secondMinkowskiConstant (reducedBasisConstant integralApproximationDegreeFactor)
        (wedgeRigidityConstant secondMinkowskiConstant) integralPointScalingConstant n d t) := by
  have size := smallNaturalBelow (h := 0) orderLe
  have degree := smallNaturalBelow (h := 0) degreeLe
  have companion := smallPowerBelow room (show n + 1 ≤ y + 1 by omega) orderLe
  have one := tower_bound_of_le_two_pow_twenty (h := 0) room 1
  have two := tower_bound_of_le_two_pow_twenty (h := 0) room 2
  have eight := tower_bound_of_le_two_pow_twenty (h := 0) room 8
  have sixteen := tower_bound_of_le_two_pow_twenty (h := 0) room 16
  have zero := tower_bound_of_le_two_pow_twenty (h := 0) room 0
  have oneHigh := tower_bound_of_le_two_pow_twenty (h := 4) room 1
  have paired := pairedSizeBelow room orderLe
  have sizeSquared := size.pow 2
  have exponentSucc := exponentBound.add one
  have slack : ImportedBelow 0 y 10 (proximitySlack n t) :=
    ((sizeSquared.mul exponentSucc).of_le2 (Nat.sub_le _ _)).mono (by decide : 4 ≤ 10)
  have volume : ImportedBelow 0 y 20 (proximityVolume n t) :=
    (((((two.mul companion).mul sizeSquared).mul paired).mul exponentSucc).of_le2
      (Nat.sub_le _ _)).mono (by decide : 14 ≤ 20)
  have wedge := wedgeCoefficientBelowTower prior room orderLe degreeLe slack volume
  have minima := minimaConstantBelow room orderLe degreeLe
  have twoPower := smallPowerBelow room (show 2 ≤ y + 1 by omega) orderLe
  have rigidityTerm := (((sixteen.mul (companion.add one)).mul twoPower).mul ((size.add one).pow 3))
  have rigidity : ImportedBelow 0 y 20 (wedgeRigidityConstant secondMinkowskiConstant n (n + 1) d) :=
    ((size.mul minima).add rigidityTerm).mono (by decide : 16 ≤ 20)
  have scaling : ImportedBelow 0 y 4 (integralPointScalingConstant d) := (two.mul degree).add two
  have mix := (((minima.add rigidity).add scaling).add one)
  have box := (((mix.mul (zero.add one)).mul paired).mul (degree.add one)).mul (companion.add one)
  have wedgeFactor := (((eight.mul sizeSquared).mul exponentSucc).mul box).up.up.up.up
  have mainTerm := wedgeFactor.mul (wedge.add oneHigh)
  have fourPower := smallPowerBelow room (show 4 ≤ y + 1 by omega) orderLe
  have correction := ((fourPower.mul size).mul (((two.mul zero).add size).add one)).up.up.up.up
  exact (mainTerm.add correction).mono (by decide : 376 ≤ 380)

end FixedProximityTowerTeaching
