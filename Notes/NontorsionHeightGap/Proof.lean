import Notes.NontorsionHeightGap.BoundedPolynomialPool
import Notes.CubicDiscriminantBound.FinitePlaceIntegrality
import Notes.CubicDiscriminantBound.ScaledGeneratorEmbeddingBound
import P.Roth.E.ExponentialZeroHeightBoundParameters
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring

/-!
# An effective non-torsion height gap

Source: [project-03 P.M09757:12–51 and 123–202](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-03/src/P/M09757.lean#L12-L202).
If a finite absolute value exceeds 1, it is at least 2 and forces a
positive height directly. Otherwise the element and all its powers
are integral. Sufficiently small height keeps the first T powers in
a bounded conjugate range, but a non-torsion element has T distinct
powers. The finite polynomial-root pool has capacity T - 1.
-/

noncomputable section

namespace NontorsionHeightGapTeaching

open NumberField Module

-- Project 03 · P.M09757 · lines 12 and 14
def distinctPowerThreshold (d : ℕ) : ℕ :=
  d * (2 * 6 ^ d + 1) ^ (d + 1) + 1

def nonTorsionHeightGapDenominator (d : ℕ) : ℕ :=
  2 * d * distinctPowerThreshold d

variable {K : Type} [Field K] [NumberField K]

omit [NumberField K] in
private theorem powerDifferenceIsOneOfEqualPowers {γ : K} (nonzero : γ ≠ 0) {a b : ℕ}
    (ordered : a < b) (samePower : γ ^ a = γ ^ b) : γ ^ (b - a) = 1 := by
  apply mul_left_cancel₀ (pow_ne_zero a nonzero)
  rw [← pow_add, Nat.add_sub_cancel' ordered.le, mul_one]
  exact samePower.symm

omit [NumberField K] in
private theorem powersOfNonTorsionInjective {γ : K} (nonzero : γ ≠ 0)
    (noPowerOne : ∀ m : ℕ, 0 < m → γ ^ m ≠ 1) : Function.Injective (fun k : ℕ => γ ^ k) := by
  intro a b samePower
  rcases Nat.lt_trichotomy a b with ordered | equal | reversed
  · exact (noPowerOne _ (Nat.sub_pos_of_lt ordered)
      (powerDifferenceIsOneOfEqualPowers nonzero ordered samePower)).elim
  · exact equal
  · exact (noPowerOne _ (Nat.sub_pos_of_lt reversed)
      (powerDifferenceIsOneOfEqualPowers nonzero reversed samePower.symm)).elim

/-- Distinct positive powers of an integral non-torsion element cannot
all lie in a pool with one fewer root. -/
private theorem notAllFirstPowersHaveSmallConjugates {γ : K} (integral : IsIntegral ℤ γ) (nonzero : γ ≠ 0)
    (noPowerOne : ∀ m : ℕ, 0 < m → γ ^ m ≠ 1)
    (small : ∀ i : Fin (distinctPowerThreshold (Module.finrank ℚ K)), ∀ embedding : K →+* ℂ,
      ‖embedding (γ ^ ((i : ℕ) + 1))‖ ≤ 3) : False := by
  classical
  let d := Module.finrank ℚ K
  let positivePowers := fun i : Fin (distinctPowerThreshold d) => γ ^ ((i : ℕ) + 1)
  have differentPowers : Function.Injective positivePowers := by
    intro i j samePower
    have sameExponent := powersOfNonTorsionInjective nonzero noPowerOne samePower
    exact Fin.ext (Nat.add_right_cancel sameExponent)
  have powersInPool (i : Fin (distinctPowerThreshold d)) : positivePowers i ∈ boundedPolynomialRoots K d (6 ^ d) :=
    memBoundedRootsOfIntegralSmallConjugates (integral.pow _) (small i)
  have enoughRoots : distinctPowerThreshold d ≤ (boundedPolynomialRoots K d (6 ^ d)).card := by
    simpa using Finset.card_le_card_of_injOn (s := Finset.univ) positivePowers
      (fun i _ => powersInPool i) differentPowers.injOn
  have cap := cardBoundedPolynomialRootsLe (K := K) d (6 ^ d)
  have impossible := enoughRoots.trans cap
  rw [distinctPowerThreshold, Nat.mul_comm ((2 * 6 ^ d + 1) ^ (d + 1)) d] at impossible
  exact Nat.not_succ_le_self _ impossible

/-- Counting proves the stated gap once the normalization and the two
local upper bounds for the chosen height have been supplied. -/
theorem heightGapOfLocalDomination {γ : K} {height relative : ℝ}
    (nonzero : γ ≠ 0) (noPowerOne : ∀ m : ℕ, 0 < m → γ ^ m ≠ 1)
    (heightNonneg : 0 ≤ height)
    (normalize : (Module.finrank ℚ K : ℝ) * height = Real.log relative)
    (embeddingBound : ∀ embedding : K →+* ℂ,
      ‖embedding γ‖ ≤ Real.exp ((Module.finrank ℚ K : ℝ) * height))
    (finiteBound : ∀ place : FinitePlace K, place γ ≤ relative) :
    1 ≤ (nonTorsionHeightGapDenominator (Module.finrank ℚ K) : ℝ) * height := by
  let d := Module.finrank ℚ K
  have thresholdGeOne : (1 : ℝ) ≤ (distinctPowerThreshold d : ℝ) := by
    unfold distinctPowerThreshold
    exact_mod_cast Nat.le_add_left 1 _
  have scaledHeightNonneg : 0 ≤ (d : ℝ) * height := mul_nonneg (Nat.cast_nonneg _) heightNonneg
  have denominatorEq :
      (nonTorsionHeightGapDenominator d : ℝ) * height =
        2 * ((distinctPowerThreshold d : ℝ) * ((d : ℝ) * height)) := by
    unfold nonTorsionHeightGapDenominator
    push_cast
    ring
  by_cases noLargeFinitePlace : ∀ place : FinitePlace K, place γ ≤ 1
  · have integral := CubicDiscriminantTeaching.integralOfFinitePlacesLeOne noLargeFinitePlace
    by_contra! belowGap
    change (nonTorsionHeightGapDenominator d : ℝ) * height < 1 at belowGap
    rw [denominatorEq] at belowGap
    have totalExponentBudget : (distinctPowerThreshold d : ℝ) * ((d : ℝ) * height) ≤ 1 := by
      linarith only [belowGap]
    refine notAllFirstPowersHaveSmallConjugates integral nonzero noPowerOne ?_
    intro i embedding
    have indexLe : (((i : ℕ) + 1 : ℕ) : ℝ) ≤ (distinctPowerThreshold d : ℝ) := by
      exact_mod_cast i.isLt
    rw [map_pow, norm_pow]
    calc
      _ ≤ Real.exp ((d : ℝ) * height) ^ ((i : ℕ) + 1) :=
        pow_le_pow_left₀ (norm_nonneg _) (embeddingBound embedding) _
      _ = Real.exp ((((i : ℕ) + 1 : ℕ) : ℝ) * ((d : ℝ) * height)) := by
        rw [← Real.exp_nat_mul]
      _ ≤ Real.exp 1 := Real.exp_le_exp.mpr
        ((mul_le_mul_of_nonneg_right indexLe scaledHeightNonneg).trans totalExponentBudget)
      _ ≤ 3 := Real.exp_one_lt_d9.le.trans (by norm_num)
  · obtain ⟨place, notLeOne⟩ := not_forall.mp noLargeFinitePlace
    have aboveOne : 1 < place γ := lt_of_not_ge notLeOne
    have atLeastTwo : (2 : ℝ) ≤ place γ := by
      rw [← FinitePlace.norm_embedding_eq place γ] at aboveOne ⊢
      exact FinitePlace.two_le_norm_of_one_lt_norm K _ aboveOne
    have logTwoLe : Real.log 2 ≤ (d : ℝ) * height := by
      rw [normalize]
      exact Real.log_le_log (by norm_num) (atLeastTwo.trans (finiteBound place))
    have amplified := mul_le_mul_of_nonneg_right thresholdGeOne scaledHeightNonneg
    change 1 ≤ (nonTorsionHeightGapDenominator d : ℝ) * height
    rw [denominatorEq]
    linarith [Real.log_two_gt_d9]

open CubicDiscriminantTeaching in
private theorem finitePlaceLePaddedRelativeHeight (place : FinitePlace K) (γ : K) :
    place γ ≤ relativeTupleMultiplicativeHeight (Fin.cons 1 ![γ] : Fin 2 → K) := by
  classical
  let localMaximum := fun other : FinitePlace K => finiteTupleNorm other (Fin.cons 1 ![γ] : Fin 2 → K)
  have maximumGeOne (other : FinitePlace K) : 1 ≤ localMaximum other :=
    oneLePaddedFiniteTupleNorm other ![γ]
  have finiteSupport : localMaximum.HasFiniteMulSupport := paddedFiniteTupleNormHasFiniteSupport ![γ]
  have localLeProduct : localMaximum place ≤ ∏ᶠ other, localMaximum other := by
    rw [finprod_eq_prod_of_mulSupport_toFinset_subset _ finiteSupport
      (Finset.subset_insert place finiteSupport.toFinset)]
    calc
      _ = ∏ other ∈ ({place} : Finset (FinitePlace K)), localMaximum other := by simp
      _ ≤ _ := Finset.prod_le_prod_of_subset_of_one_le₀
        (Finset.singleton_subset_iff.mpr (Finset.mem_insert_self _ _))
        (fun other _ => zero_le_one.trans (maximumGeOne other))
        (fun other _ _ => maximumGeOne other)
  have localLeHeight : localMaximum place ≤ relativeTupleMultiplicativeHeight (Fin.cons 1 ![γ] : Fin 2 → K) :=
    localLeProduct.trans (le_mul_of_one_le_left
      (zero_le_one.trans ((maximumGeOne place).trans localLeProduct)) (oneLeWeightedInfiniteTupleProduct ![γ]))
  have coordinateLe : place γ ≤ localMaximum place := by
    simpa only [Matrix.cons_val_zero] using finitePlaceGeneratorLePaddedNorm place ![γ] 0
  exact coordinateLe.trans localLeHeight

open CubicDiscriminantTeaching in
private theorem embeddingNormLePaddedRelativeHeight (embedding : K →+* ℂ) (γ : K) :
    ‖embedding γ‖ ≤ relativeTupleMultiplicativeHeight (Fin.cons 1 ![γ] : Fin 2 → K) := by
  let place := InfinitePlace.mk embedding
  have coordinateLe : place γ ≤ infiniteTupleNorm place (Fin.cons 1 ![γ] : Fin 2 → K) := by
    simpa only [Matrix.cons_val_zero] using infinitePlaceGeneratorLePaddedNorm place ![γ] 0
  calc
    ‖embedding γ‖ = place γ := (InfinitePlace.apply embedding γ).symm
    _ ≤ infiniteTupleNorm place (Fin.cons 1 ![γ] : Fin 2 → K) := coordinateLe
    _ ≤ ∏ other : InfinitePlace K, infiniteTupleNorm other (Fin.cons 1 ![γ] : Fin 2 → K) ^ other.mult :=
      paddedInfiniteNormLeWeightedProduct place ![γ]
    _ ≤ _ := le_mul_of_one_le_right (zero_le_one.trans (oneLeWeightedInfiniteTupleProduct ![γ]))
      (one_le_finprod fun other => oneLePaddedFiniteTupleNorm other ![γ])

/-- The non-torsion height-gap input of P.M18667, with the original
coefficient and the original normalized tuple height. -/
theorem heightGapOfNotRootOfUnity :
    ArithmeticCore.Roth2.Subspace2.NonTorsionHeightLowerBound nonTorsionHeightGapDenominator := by
  intro K _ _ d degree γ nonzero noPowerOne
  subst d
  let relative := CubicDiscriminantTeaching.relativeTupleMultiplicativeHeight (Fin.cons 1 ![γ] : Fin 2 → K)
  let height := ArithmeticCore.Roth2.Subspace2.formHeight2 ![γ]
  have relativeGeOne : 1 ≤ relative := CubicDiscriminantTeaching.oneLePaddedRelativeTupleHeight ![γ]
  have degreePos : (0 : ℝ) < (Module.finrank ℚ K : ℝ) := Nat.cast_pos.mpr Module.finrank_pos
  have heightNonneg : 0 ≤ height := div_nonneg (Real.log_nonneg relativeGeOne) degreePos.le
  have normalize : (Module.finrank ℚ K : ℝ) * height = Real.log relative := by
    change (Module.finrank ℚ K : ℝ) * (Real.log relative / (Module.finrank ℚ K : ℝ)) = Real.log relative
    exact mul_div_cancel₀ _ degreePos.ne'
  have embeddingBound (embedding : K →+* ℂ) :
      ‖embedding γ‖ ≤ Real.exp ((Module.finrank ℚ K : ℝ) * height) := by
    rw [normalize, Real.exp_log (zero_lt_one.trans_le relativeGeOne)]
    exact embeddingNormLePaddedRelativeHeight embedding γ
  exact heightGapOfLocalDomination nonzero noPowerOne heightNonneg normalize embeddingBound
    (fun place => finitePlaceLePaddedRelativeHeight place γ)

end NontorsionHeightGapTeaching
