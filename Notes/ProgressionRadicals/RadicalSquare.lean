module
public import P.Consequences.A.ArithmeticProgressionPowerDefinitions

public section

/-!
# Small primes supply a correction to the squared radical

In `rad(m)^2`, every prime divisor is squared. At a large prime this
is paid for by its exponent in `m`, under the square-divisibility
hypothesis. At a small prime the correction supplies one extra copy
of that prime. Compare all these factors directly before multiplying.

Source: the original project-05 archive, P.M95054,
lines 10–33 (`w464920`). The reversible reading is
`Edition/P/Consequences/R/RadicalSquareWithSmallPrimeCorrection.lean`,
lines 15–38 (`ArithmeticResults.radical_sq_le_small_radical_mul`).
-/

namespace ProgressionBoundsTeaching

open ArithmeticResults StatementData
open scoped BigOperators

-- Project 05 · P.M95054 · lines 10–33 · w464920 · adapted
/-- Each large prime pays for its square in the factorization of `m`;
the small-prime radical supplies the other copy at a small prime. -/
theorem radicalSquareLeSmallPrimeCorrection {K m : ℕ} (mPositive : 0 < m)
    (largePrimeSquares : ∀ p, p.Prime → K ≤ p → p ∣ m → p ^ 2 ∣ m) :
    abcRadical m ^ 2 ≤ smallPrimeRadical K m * m := by
  let correction (p : ℕ) : ℕ := if p < K then p else 1
  have squareLeCorrectedPower (p : ℕ) (member : p ∈ m.primeFactors) :
      p ^ 2 ≤ correction p * p ^ m.factorization p := by
    have prime := Nat.prime_of_mem_primeFactors member
    have divides := Nat.dvd_of_mem_primeFactors member
    by_cases small : p < K
    · have oneLeExponent : 1 ≤ m.factorization p :=
        Nat.succ_le_of_lt (prime.factorization_pos_of_dvd mPositive.ne' divides)
      calc
        p ^ 2 = p * p ^ 1 := by rw [pow_one, sq]
        _ ≤ p * p ^ m.factorization p :=
          Nat.mul_le_mul_left p (Nat.pow_le_pow_right prime.pos oneLeExponent)
        _ = _ := by simp only [correction, ite_eq_left small]
    · have squareDivides : p ^ 2 ∣ m := largePrimeSquares p prime (not_lt.mp small) divides
      have twoLeExponent : 2 ≤ m.factorization p :=
        (prime.pow_dvd_iff_le_factorization mPositive.ne').mp squareDivides
      simpa only [correction, ite_eq_right small, one_mul] using
        Nat.pow_le_pow_right prime.pos twoLeExponent

  have correctionProduct : (∏ p ∈ m.primeFactors, correction p) = smallPrimeRadical K m := by
    change (∏ p ∈ m.primeFactors, if p < K then p else 1) =
      ∏ p ∈ m.primeFactors.filter (· < K), p
    rw [Finset.prod_filter]
  have factorizationProduct : (∏ p ∈ m.primeFactors, p ^ m.factorization p) = m := by
    rw [← Nat.prod_factorization_eq_prod_primeFactors]
    exact Nat.prod_factorization_pow_eq_self mPositive.ne'
  calc
    abcRadical m ^ 2 = ∏ p ∈ m.primeFactors, p ^ 2 := by
      change (∏ p ∈ m.primeFactors, p) ^ 2 = ∏ p ∈ m.primeFactors, p ^ 2
      exact (Finset.prod_pow _ _ _).symm
    _ ≤ ∏ p ∈ m.primeFactors, correction p * p ^ m.factorization p :=
      Finset.prod_le_prod squareLeCorrectedPower
    _ = smallPrimeRadical K m * m := by
      rw [Finset.prod_mul_distrib, correctionProduct, factorizationProduct]

end ProgressionBoundsTeaching
