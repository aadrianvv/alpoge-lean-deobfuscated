module
public import P.Consequences.A.ArithmeticProgressionPowerDefinitions

public section

/-!
# An upper bound for the radical of the selected product

The radical counts every prime once. The radical of a product is
therefore at most the product of the radicals of its factors.

Apply the endpoint comparison to each term before multiplying:
if k³ ≤ H², then k⁶ · H⁵ ≤ H⁹. Thirty tenth-power term bounds
give H²⁷⁰ = (H²⁷)¹⁰, so the tenth power can be cancelled in ℕ.

Source: the original project-05 archive, P.M10450,
lines 23–24 and 26–41 (radical of 1 and two-factor inequality), and
120–135 (local product bound). The reversible Edition places these
at lines 28–29, 31–46, and 125–140, respectively. Neither the
subsequent endpoint argument nor the lower bound is used here.
-/

namespace ProgressionBoundsTeaching

open ArithmeticResults StatementData
open scoped BigOperators

-- Project 05 · P.M10450 · lines 23–24 · w310170 · adapted
private theorem radicalOneLeOne : abcRadical 1 ≤ 1 := by
  change (∏ p ∈ (1 : ℕ).primeFactors, p) ≤ 1
  simp

private theorem radicalPositive (m : ℕ) : 0 < abcRadical m :=
  Finset.prod_pos fun _ member => (Nat.prime_of_mem_primeFactors member).pos

-- Project 05 · P.M10450 · lines 26–41 · w110958 · adapted
/-- Keep all primes of the first factor and add only the new primes
from the second factor. Reintroducing the shared primes can only
increase the product. -/
private theorem radicalMulLe (x y : ℕ) : abcRadical (x * y) ≤ abcRadical x * abcRadical y := by
  have radicalZero : abcRadical 0 = 1 := by
    change (∏ p ∈ (0 : ℕ).primeFactors, p) = 1
    simp
  rcases Nat.eq_zero_or_pos x with rfl | xPositive
  · rw [zero_mul, radicalZero, one_mul]
    exact Nat.succ_le_of_lt (radicalPositive y)
  rcases Nat.eq_zero_or_pos y with rfl | yPositive
  · rw [mul_zero, radicalZero, mul_one]
    exact Nat.succ_le_of_lt (radicalPositive x)
  let newPrimes := y.primeFactors \ x.primeFactors
  have disjoint : Disjoint x.primeFactors newPrimes := Finset.disjoint_sdiff
  have support : (x * y).primeFactors = x.primeFactors ∪ newPrimes :=
    (Nat.primeFactors_mul xPositive.ne' yPositive.ne').trans Finset.union_sdiff_self_eq_union.symm
  have newPrimesSubset : newPrimes ⊆ y.primeFactors := Finset.sdiff_subset
  have newPrimesBound : ∏ p ∈ newPrimes, p ≤ abcRadical y :=
    Finset.prod_le_prod_of_subset_of_one_le newPrimesSubset fun p member _ =>
      Nat.succ_le_of_lt (Nat.prime_of_mem_primeFactors member).pos
  calc
    abcRadical (x * y) = ∏ p ∈ (x.primeFactors ∪ newPrimes), p := by
      change (∏ p ∈ (x * y).primeFactors, p) =
        ∏ p ∈ (x.primeFactors ∪ newPrimes), p
      rw [support]
    _ = abcRadical x * ∏ p ∈ newPrimes, p := Finset.prod_union disjoint
    _ ≤ abcRadical x * abcRadical y := Nat.mul_le_mul_left _ newPrimesBound

/-- The submultiplicativity inequality extends to finite products. -/
private theorem radicalOfFiniteProductLe {ι : Type*} (indices : Finset ι) (terms : ι → ℕ) :
    abcRadical (∏ i ∈ indices, terms i) ≤ ∏ i ∈ indices, abcRadical (terms i) :=
  Finset.le_prod_of_submultiplicative abcRadical radicalOneLeOne radicalMulLe indices terms

-- Project 05 · P.M10450 · lines 120–135 · local w051453 · adapted
/-- Close the local product judgment from thirty per-term estimates
and the hypothesis that the cube of the length is at most the square
of the last term. The per-term estimates are premises, not conclusions
of this declaration. -/
theorem selectedProductRadicalUpperBound {first step k : ℕ} {T : Finset ℕ}
    (thirty : T.card = 30)
    (perTermBound : ∀ i ∈ T, abcRadical (first + i * step) ^ 10 ≤
      k ^ 6 * progressionLastTerm first step k ^ 5)
    (lengthCubeLe : k ^ 3 ≤ progressionLastTerm first step k * progressionLastTerm first step k) :
    abcRadical (∏ i ∈ T, (first + i * step)) ≤ progressionLastTerm first step k ^ 27 := by
  let H := progressionLastTerm first step k
  let term (i : ℕ) := first + i * step
  have oneTermBudget : k ^ 6 * H ^ 5 ≤ H ^ 9 := by
    calc
      k ^ 6 * H ^ 5 = (k ^ 3) ^ 2 * H ^ 5 := by rw [← pow_mul]
      _ ≤ (H * H) ^ 2 * H ^ 5 :=
        Nat.mul_le_mul_right _ (Nat.pow_le_pow_left lengthCubeLe 2)
      _ = H ^ 9 := by rw [← sq, ← pow_mul, ← pow_add]
  have productPowerBound :
      abcRadical (∏ i ∈ T, term i) ^ 10 ≤ (H ^ 27) ^ 10 := by
    calc
      abcRadical (∏ i ∈ T, term i) ^ 10 ≤ (∏ i ∈ T, abcRadical (term i)) ^ 10 :=
        Nat.pow_le_pow_left (radicalOfFiniteProductLe T term) 10
      _ = ∏ i ∈ T, abcRadical (term i) ^ 10 := (Finset.prod_pow _ _ _).symm
      _ ≤ ∏ _i ∈ T, H ^ 9 :=
        Finset.prod_le_prod fun i member => (perTermBound i member).trans oneTermBudget
      _ = H ^ (9 * 30) := by rw [Finset.prod_const, thirty, ← pow_mul]
      _ = (H ^ 27) ^ 10 := by rw [← pow_mul]
  exact le_of_pow_le_pow_left₀ (by decide) (Nat.zero_le _) productPowerBound

end ProgressionBoundsTeaching
