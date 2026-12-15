module
public import Notes.ProgressionRadicals.ProductRadical
public import Notes.ProgressionRadicals.RadicalSquare
import P.Consequences.L.LargePrimesInPerfectPowerProgressions
import Mathlib.Tactic.NormNum

public section

/-!
# Radical estimates for the selected terms of a progression

The same set of thirty selected indices goes in two directions.
Shifting a window of width 600 to zero lets the homogeneous radical
hypothesis bound the radical of the selected product from below.
In the other direction, the perfect-power hypothesis supplies square
divisibility at every prime at least the progression length. The
small-prime correction then bounds the tenth power of each term's
radical, using the last term as a uniform size bound.

Source: the original project-05 archive, P.M10450,
lines 54–56, 86–109, 111–119 and 136–137. The Edition displays these
steps at lines 59–61, 91–114, 116–124 and 141–142 of
`P.Consequences.P.ProgressionEndpointRadicalThreshold`. Its local
proofs are not named theorems. This module does not prove the
subsequent bound on the radical of the entire selected product.
-/

namespace ProgressionBoundsTeaching

open ArithmeticResults StatementData
open scoped BigOperators

-- Project 05 · P.M10450 · lines 86–109 and 136–137 · reindexed lower bound · adapted
/-- Shift the thirty window indices, preserving the product and
the coprimality of the first term with the common difference. -/
private theorem selectedWindowRadicalLowerBound {K : ℕ → ℕ → ℕ → ℕ}
    (radicalBound : HomogeneousRadicalBound K) {T : Finset ℕ}
    {j first step : ℕ} (thirty : T.card = 30)
    (firstPositive : 0 < first) (coprime : first.Coprime step)
    (insideWindow : ∀ i ∈ T, j ≤ i ∧ i < j + 600) :
    max ((first + j * step : ℕ) : ℝ) (step : ℝ) ^ (55 / 2 : ℝ) ≤
      (K 30 (600 ^ 30) 1 : ℝ) * (abcRadical (∏ i ∈ T, (first + i * step)) : ℝ) := by
  let offsets := T.image (fun i => i - j)
  have offsetInjective : Set.InjOn (fun i => i - j) T := by
    intro x hx y hy sameOffset
    change x - j = y - j at sameOffset
    have leftX := (insideWindow x hx).1
    have leftY := (insideWindow y hy).1
    omega
  have offsetCount : offsets.card = 30 := (Finset.card_image_of_injOn offsetInjective).trans thirty
  have offsetsInRange : offsets ⊆ Finset.range 600 := by
    intro t ht
    obtain ⟨i, member, rfl⟩ := Finset.mem_image.mp ht
    have windowBounds := insideWindow i member
    exact Finset.mem_range.mpr (by omega)
  have shiftedPositive : 0 < first + j * step :=
    firstPositive.trans_le (Nat.le_add_right first (j * step))
  have shiftedCoprime : (first + j * step).Coprime step :=
    (Nat.coprime_add_mul_right_left first step j).mpr coprime
  have bound := radicalBoundForProgressionProduct radicalBound 600 1
    offsetsInRange shiftedPositive shiftedCoprime
  have sameProduct : ∏ t ∈ offsets, (first + j * step + t * step) =
      ∏ i ∈ T, (first + i * step) := by
    change (∏ t ∈ T.image (fun i => i - j), (first + j * step + t * step)) = _
    rw [Finset.prod_image offsetInjective]
    refine Finset.prod_congr rfl fun i member => ?_
    rw [Nat.add_assoc, ← Nat.add_mul, Nat.add_sub_cancel' (insideWindow i member).1]
  have exponentAtThirty : (30 : ℝ) - 2 - 1 / ((1 : ℝ) + 1) = 55 / 2 := by norm_num
  simpa only [offsetCount, sameProduct, Nat.cast_ofNat, Nat.cast_one, exponentAtThirty] using bound

-- Project 05 · P.M10450 · lines 54–56 and 111–119 · local w062432 · adapted
/-- The selected terms satisfy the original per-term tenth-power bound.
The window inequalities in `selected` are carried forward from the
shared input; the upper bound uses only its first two components. -/
theorem selectedTermRadicalUpperBound {first step k y exponent j : ℕ} {T : Finset ℕ}
    (progression : IsPerfectPowerProgression first step k y exponent)
    (selected : ∀ i ∈ T, i < k ∧ smallPrimeRadical k (first + i * step) ^ 5 ≤ k ^ 6 ∧
      j ≤ i ∧ i < j + 600) :
    ∀ i ∈ T, abcRadical (first + i * step) ^ 10 ≤
      k ^ 6 * progressionLastTerm first step k ^ 5 := by
  intro i member
  have inRange := (selected i member).1
  have smallPrimeBudget := (selected i member).2.1
  let term := first + i * step
  let last := progressionLastTerm first step k
  have termPositive : 0 < term := progression.1.trans_le (Nat.le_add_right first (i * step))
  have termLeLast : term ≤ last := by
    have indexLeLast : i ≤ k - 1 := by omega
    exact Nat.add_le_add_left (Nat.mul_le_mul_right step indexLeLast) first
  have largePrimeSquares (p : ℕ) (prime : p.Prime) (large : k ≤ p) (divides : p ∣ term) :
      p ^ 2 ∣ term :=
    large_prime_sq_dvd_progression_term progression prime large inRange divides
  have squaredRadicalBound := radicalSquareLeSmallPrimeCorrection termPositive largePrimeSquares
  calc
    abcRadical term ^ 10 = (abcRadical term ^ 2) ^ 5 := by rw [← pow_mul]
    _ ≤ (smallPrimeRadical k term * last) ^ 5 :=
      Nat.pow_le_pow_left (squaredRadicalBound.trans (Nat.mul_le_mul_left _ termLeLast)) 5
    _ = smallPrimeRadical k term ^ 5 * last ^ 5 := mul_pow _ _ _
    _ ≤ k ^ 6 * last ^ 5 := Nat.mul_le_mul_right _ smallPrimeBudget

-- Project 05 · P.M10450 · combine the two local judgments · adapted
/-- Apply the lower and upper estimates to the same selected window.
The lower bound concerns the product; the upper bound is per term. -/
theorem selectedWindowRadicalEstimates {K : ℕ → ℕ → ℕ → ℕ}
    (radicalBound : HomogeneousRadicalBound K)
    {first step k y exponent j : ℕ} {T : Finset ℕ}
    (progression : IsPerfectPowerProgression first step k y exponent) (thirty : T.card = 30)
    (selected : ∀ i ∈ T, i < k ∧ smallPrimeRadical k (first + i * step) ^ 5 ≤ k ^ 6 ∧
      j ≤ i ∧ i < j + 600) :
    (max ((first + j * step : ℕ) : ℝ) (step : ℝ) ^ (55 / 2 : ℝ) ≤
      (K 30 (600 ^ 30) 1 : ℝ) * (abcRadical (∏ i ∈ T, (first + i * step)) : ℝ)) ∧
    (∀ i ∈ T, abcRadical (first + i * step) ^ 10 ≤ k ^ 6 * progressionLastTerm first step k ^ 5) :=
  ⟨selectedWindowRadicalLowerBound radicalBound thirty progression.1 progression.2.2.1
    (fun i member => (selected i member).2.2), selectedTermRadicalUpperBound progression selected⟩

end ProgressionBoundsTeaching
