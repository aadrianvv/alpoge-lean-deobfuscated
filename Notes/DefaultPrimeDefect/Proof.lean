import Lean.Elab.Tactic.Omega
import Mathlib.Algebra.Order.Ring.Nat
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import RationalAbc.LargeCase

/-!
Project 03 · P.M79380:8–24.
An existing height–conductor estimate at scale P gives a power of two.
Choose P = k + 2. At this scale n ≤ P and P ≥ 3; absorb the fixed factor
2^85 into P^70, then count the remaining degrees 7 + 2 + 1.
The prime-selection proof stays an input. Increasing both thresholds
uses it on a smaller range of allowed inputs, not a different set of primes.
-/

namespace DefaultPrimeDefectTeaching

open RationalAbcReading (FiniteBound FiniteBoundMonotone UniformFiniteBound)

-- Project 03 · P.M79380 · line 8 · adapted
/-- The fixed integer threshold used by the archived tower-A route. -/
def defaultPrimeDefectBound (k : ℕ) : ℕ := 2 ^ ((k + 2) ^ 80)

/-- The preceding height–conductor estimate, at its original parameters. -/
def PriorHeightConductorBound (growth : ℕ → ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ {a s n k P : ℕ}, 2 ≤ P → s ≤ P → a ≤ 2 ^ 15 * P ^ 3 → 0 < n →
    4 * n ≤ 2 ^ (800 * P) → k ≤ 2 ^ (2 ^ 17 * (P * n)) →
    growth a s n k ≤ 2 ^ (2 ^ 85 * (P ^ 7 * n ^ 2 * n))

private theorem exponentFitsAtChosenBase {base n : ℕ} (threeLe : 3 ≤ base) (nLe : n ≤ base) :
    2 ^ 85 * (base ^ 7 * n ^ 2 * n) ≤ base ^ 80 := by
  have fixedFactorLe : 2 ^ 85 ≤ base ^ 70 := by
    calc
      2 ^ 85 ≤ (3 : ℕ) ^ 70 := by norm_num
      _ ≤ base ^ 70 := Nat.pow_le_pow_left threeLe 70
  have variableFactorLe : base ^ 7 * n ^ 2 * n ≤ base ^ 7 * base ^ 2 * base :=
    Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left nLe 2)) nLe
  calc
    _ ≤ base ^ 70 * (base ^ 7 * base ^ 2 * base) :=
      Nat.mul_le_mul fixedFactorLe variableFactorLe
    _ = base ^ 80 := by ring

-- Project 03 · P.M79380 · lines 10–20 · adapted
/-- Replace the enlarged growth at equal outer size parameters by one bound in k. -/
theorem enlargedGrowthBelowDefault
    {growth : ℕ → ℕ → ℕ → ℕ → ℕ} (prior : PriorHeightConductorBound growth)
    {s n k : ℕ} (positiveN : 0 < n) (nLeK : n ≤ k) (sLeK : s ≤ k) :
    growth k s n k ≤ defaultPrimeDefectBound k := by
  let base := k + 2
  have kLeBase : k ≤ base := by dsimp [base]; omega
  have threeLeBase : 3 ≤ base := by dsimp [base]; omega
  have nLeBase := nLeK.trans kLeBase
  have sizeLeCube : k ≤ 2 ^ 15 * base ^ 3 := by
    have baseLeCube : base ≤ base ^ 3 := Nat.le_self_pow (by decide) _
    exact kLeBase.trans (baseLeCube.trans (Nat.le_mul_of_pos_left _ (by decide)))
  have scaledCount : 4 * n ≤ 2 ^ (800 * base) := by
    calc
      4 * n ≤ 4 * base := Nat.mul_le_mul_left _ nLeBase
      _ ≤ 800 * base := Nat.mul_le_mul_right _ (by decide)
      _ ≤ 2 ^ (800 * base) := Nat.lt_two_pow_self.le
  have primeSize : k ≤ 2 ^ (2 ^ 17 * (base * n)) := by
    calc
      k ≤ base := kLeBase
      _ ≤ base * n := Nat.le_mul_of_pos_right _ positiveN
      _ ≤ 2 ^ 17 * (base * n) := Nat.le_mul_of_pos_left _ (by decide)
      _ ≤ 2 ^ (2 ^ 17 * (base * n)) := Nat.lt_two_pow_self.le
  have atBase := prior (P := base) (by omega) (sLeK.trans kLeBase)
    sizeLeCube positiveN scaledCount primeSize
  calc
    growth k s n k ≤ 2 ^ (2 ^ 85 * (base ^ 7 * n ^ 2 * n)) := atBase
    _ ≤ 2 ^ (base ^ 80) :=
      Nat.pow_le_pow_right (by decide) (exponentFitsAtChosenBase threeLeBase nLeBase)
    _ = defaultPrimeDefectBound k := rfl

def UniformAtSingleCutoff (C : FiniteBound) (B : ℕ → ℕ) : Prop :=
  ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ),
    Fintype.card ι ≤ k → Fintype.card κ ≤ k → Fintype.card φ ≤ k →
      0 < n → n ≤ k → s ≤ k → C ι κ φ n s k (B k) (B k)

-- Project 03 · P.M79380 · lines 22–24 · adapted
/-- Set the separate size to k, then raise each threshold using the same numeric bound. -/
theorem useDefaultPrimeDefectCutoffs {C : FiniteBound} {growth : ℕ → ℕ → ℕ → ℕ → ℕ}
    (prior : PriorHeightConductorBound growth)
    (source : UniformFiniteBound C growth) (raise : FiniteBoundMonotone C) :
    UniformAtSingleCutoff C defaultPrimeDefectBound := by
  intro iota kappa phi _ _ _ n s k cardIota cardKappa cardPhi positiveN nLeK sLeK
  have positiveK := positiveN.trans_le nLeK
  have original := source iota kappa phi n s k k cardIota cardKappa cardPhi
    positiveK le_rfl positiveN nLeK sLeK
  have cutoffLe := enlargedGrowthBelowDefault prior positiveN nLeK sLeK
  exact raise original cutoffLe cutoffLe

end DefaultPrimeDefectTeaching
