import P.Arithmetic.E.ExplicitTowerBoundsForAbcConstants
import Notes.RecurrenceCoefficientTowerTail.WedgeAndProximity

/-!
Project 03 · P.M15024:248–258.
Two previously bounded ingredients enter the exact K30 formula. The
relation size is squared before selecting a block, then the block size
enters the prime threshold. Each growth lemma has a zero-allowance
input, so the existing allowance moves to the bottom entry first.
The terminal height-four estimate is a bound on the numerical kernel,
not on what that kernel can certify in a number field.
-/

namespace FixedK30TowerTeaching

open ArithmeticCore ArithmeticCore.E.TowerArith
open FixedProximityTowerTeaching

attribute [local irreducible] ImportedBelow

/-- The earlier K22 budget: the total presentation size stays at height three. -/
def RelationSizeEnvelope (size : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ {y N q d t u : ℕ}, 20 ≤ y → ImportedBelow 0 y 0 N → ImportedBelow 0 y 0 q →
    ImportedBelow 0 y 0 d → ImportedBelow 0 y 0 t → ImportedBelow 0 y 0 u →
    ImportedBelow 3 y 150 (size N q d t u)

/-- The earlier K28 budget: the total auxiliary cost stays at height one. -/
def AuxiliaryCostEnvelope (auxiliary : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ {y N q d t u : ℕ}, 20 ≤ y → ImportedBelow 0 y 0 N → ImportedBelow 0 y 0 q →
    ImportedBelow 0 y 0 d → ImportedBelow 0 y 0 t → ImportedBelow 0 y 0 u →
    ImportedBelow 1 y 90 (auxiliary N q d t u)

/-- The known numerical growth bound for the prime threshold. It says
nothing about selecting a prime or finding a certificate. -/
def PrimeThresholdEnvelope (threshold : ℕ → ℕ) : Prop :=
  ∀ {h y k : ℕ}, 20 ≤ y → ImportedBelow h y 0 k →
    ImportedBelow (h + 1) y 130 (threshold k)

/-- The K30 numerical formula, keeping the block polynomial, both
successor margins in the prime-selection factor, and the final height terms. -/
def normalHeightKernel (size auxiliary : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) (threshold : ℕ → ℕ)
    (N q d t u : ℕ) : ℕ :=
  let instanceSize := 5 * size N q d t u ^ 2
  let block := importedBlockSize instanceSize
  let primeSelection := (threshold block + 1) * (block + 1)
  (primeSelection + 1) * (auxiliary N q d t u + 1) + (u + 1) + 6 * d ^ 2 * N ^ 2

/-- The relation count enters the selector through the exact square padding. -/
private theorem paddedRelationSizeBelow {y size : ℕ} (room : 20 ≤ y)
    (sizeBelow : ImportedBelow 3 y 150 size) : ImportedBelow 3 y 160 (5 * size ^ 2) := by
  have five := tower_bound_of_le_two_pow_twenty (h := 3) room 5
  have squared : ImportedBelow 3 y 152 (size ^ 2) := sizeBelow.pow 2
  exact (five.mul squared).mono (by decide : 154 ≤ 160)

/-- Move the allowance of 160 into the bottom entry before applying the
existing block-size estimate. Restoring it leaves allowance 190. -/
private theorem blockSizeAfterPaddingBelow {y k : ℕ} (room : 20 ≤ y)
    (padded : ImportedBelow 3 y 160 k) : ImportedBelow 3 y 190 (importedBlockSize k) := by
  have atShiftedBase : ImportedBelow 3 (y + 160) 30 (importedBlockSize k) :=
    block_size_tower_bound (by omega) padded.absorb_shift
  exact atShiftedBase.restore_shift

/-- The prime threshold raises the height once. Its allowance of 130 is
added to the block's 190, at the same original bottom entry. -/
private theorem primeThresholdAfterBlockBelow {threshold : ℕ → ℕ} {y k : ℕ}
    (prime : PrimeThresholdEnvelope threshold) (room : 20 ≤ y)
    (block : ImportedBelow 3 y 190 k) : ImportedBelow 4 y 320 (threshold k) := by
  have atShiftedBase : ImportedBelow 4 (y + 190) 130 (threshold k) :=
    prime (by omega) block.absorb_shift
  exact atShiftedBase.restore_shift

/-- The original numerical K30 frontier follows from the earlier size
and auxiliary budgets and the known prime-threshold growth, without
calling the archived composite K30 theorem. -/
theorem normalHeightKernelBelowTower {size auxiliary : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ}
    {threshold : ℕ → ℕ} (sizeEstimate : RelationSizeEnvelope size)
    (auxiliaryEstimate : AuxiliaryCostEnvelope auxiliary) (prime : PrimeThresholdEnvelope threshold) :
    Kappa30Envelope (normalHeightKernel size auxiliary threshold) := by
  intro y N q d t u room orderBound countBound degreeBound exponentBound volumeBound
  have relationBelow := sizeEstimate room orderBound countBound degreeBound exponentBound volumeBound
  have auxiliaryBelow := auxiliaryEstimate room orderBound countBound degreeBound exponentBound volumeBound
  let paddedSize := 5 * size N q d t u ^ 2
  let block := importedBlockSize paddedSize
  have padded : ImportedBelow 3 y 160 paddedSize := paddedRelationSizeBelow room relationBelow
  have blockBound : ImportedBelow 3 y 190 block := blockSizeAfterPaddingBelow room padded
  have thresholdBound : ImportedBelow 4 y 320 (threshold block) :=
    primeThresholdAfterBlockBelow prime room blockBound
  have one := tower_bound_of_le_two_pow_twenty (h := 4) room 1
  have six := tower_bound_of_le_two_pow_twenty (h := 4) room 6
  have selected : ImportedBelow 4 y 324 ((threshold block + 1) * (block + 1)) :=
    (thresholdBound.add one).mul (blockBound.up.add one)
  have mainTerm : ImportedBelow 4 y 328
      (((threshold block + 1) * (block + 1) + 1) * (auxiliary N q d t u + 1)) :=
    (selected.add one).mul (auxiliaryBelow.up.up.up.add one)
  have volumeTerm : ImportedBelow 4 y 2 (u + 1) := volumeBound.up.up.up.up.add one
  have degreeTerm : ImportedBelow 4 y 6 (6 * d ^ 2 * N ^ 2) :=
    (six.mul (degreeBound.up.up.up.up.pow 2)).mul (orderBound.up.up.up.up.pow 2)
  -- The actual sum costs 332 units; keep the archive's uniform 340.
  exact ((mainTerm.add volumeTerm).add degreeTerm).mono (by decide : 332 ≤ 340)

end FixedK30TowerTeaching
