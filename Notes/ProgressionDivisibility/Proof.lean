module
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Order.Interval.Finset.Nat
public import P.Consequences.A.ArithmeticProgressionPowerDefinitions
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Data.Nat.GCD.BigOperators
import Mathlib.Data.Nat.Multiplicity
import Mathlib.NumberTheory.Primorial

public section

/-!
# Divisibility counts and small-prime radical budgets for a progression

Project 05, P.M09582. The bucket count comes first. The product bound
then counts actual prime-factor incidences by prime, and the factorial
and primorial estimates pay for the two parts of the exponent budget.
-/

namespace ProgressionBoundsTeaching

-- Project 05 · P.M09582 · lines 27–55 · w548045 · adapted
/-- Each bucket of width `p` contains at most one divisible term.
The bucket count bounds the number of hits even for a short last bucket. -/
theorem cardPrimeDivisibleInProgressionInterval {n d p : ℕ} (a L : ℕ)
    (prime : p.Prime) (coprime : n.Coprime d) :
    ((Finset.Ico a (a + L)).filter (fun i => p ∣ n + i * d)).card ≤ L / p + 1 := by
  let hits := (Finset.Ico a (a + L)).filter (fun i => p ∣ n + i * d)
  let bucket (i : ℕ) := (i - a) / p

  -- A hit rules out p dividing the step. No separate empty case is needed.
  have stepNotDivisible {i : ℕ} (dividesTerm : p ∣ n + i * d) : ¬ p ∣ d := by
    intro dividesStep
    have dividesFirst : p ∣ n :=
      (Nat.dvd_add_left (dvd_mul_of_dvd_right dividesStep i)).mp dividesTerm
    have dividesOne := coprime.gcd_eq_one ▸ Nat.dvd_gcd dividesFirst dividesStep
    exact prime.not_dvd_one dividesOne

  have noOrderedPair {i j : ℕ} (iHit : i ∈ hits) (jHit : j ∈ hits)
      (ordered : i < j) (sameBucket : bucket i = bucket j) : False := by
    have rightOfStartI := (Finset.mem_Ico.mp (Finset.mem_filter.mp iHit).1).1
    have rightOfStartJ := (Finset.mem_Ico.mp (Finset.mem_filter.mp jHit).1).1
    have modI := Nat.mod_add_div (i - a) p
    have modJ := Nat.mod_add_div (j - a) p
    have remainderLt := Nat.mod_lt (j - a) prime.pos
    have shortGap : j - i < p := by
      change (i - a) / p = (j - a) / p at sameBucket
      rw [← sameBucket] at modJ
      omega
    have dividesEarlier := (Finset.mem_filter.mp iHit).2
    have dividesLater := (Finset.mem_filter.mp jHit).2
    have splitLater : n + j * d = (n + i * d) + (j - i) * d := by
      rw [Nat.add_assoc, ← Nat.add_mul, Nat.add_sub_cancel' ordered.le]
    rw [splitLater] at dividesLater
    have dividesGap : p ∣ j - i :=
      (prime.dvd_mul.mp ((Nat.dvd_add_right dividesEarlier).mp dividesLater)).resolve_right
        (stepNotDivisible dividesEarlier)
    exact (not_le_of_gt shortGap) (Nat.le_of_dvd (Nat.sub_pos_of_lt ordered) dividesGap)

  have bucketInRange : ∀ i ∈ hits, bucket i ∈ Finset.range (L / p + 1) := by
    intro i member
    have beforeEnd := (Finset.mem_Ico.mp (Finset.mem_filter.mp member).1).2
    have offsetLe : i - a ≤ L := by omega
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right offsetLe))
  have bucketInjective : Set.InjOn bucket hits := by
    intro i iHit j jHit sameBucket
    by_contra different
    rcases lt_or_gt_of_ne different with ordered | ordered
    · exact noOrderedPair iHit jHit ordered sameBucket
    · exact noOrderedPair jHit iHit ordered sameBucket.symm
  simpa only [Finset.card_range] using
    Finset.card_le_card_of_injOn bucket bucketInRange bucketInjective

end ProgressionBoundsTeaching

namespace ProgressionBoundsTeaching

open ArithmeticResults
open scoped BigOperators

-- Project 05 · P.M09582 · lines 8–25 · w744450 · adapted
/-- Each prime contributes at least its first factorial valuation term.
The powers of distinct primes then divide the factorial together. -/
private theorem floorPrimePowersDvdFactorial (L : ℕ) (primes : Finset ℕ)
    (allPrime : ∀ p ∈ primes, p.Prime) :
    ∏ p ∈ primes, p ^ (L / p) ∣ L.factorial := by
  induction primes using Finset.induction_on with
  | empty => simp
  | insert p rest fresh ih =>
    rw [Finset.prod_insert fresh]
    have prime := allPrime p (Finset.mem_insert_self p rest)
    have restPrimes : ∀ q ∈ rest, q.Prime := fun q member =>
      allPrime q (Finset.mem_insert_of_mem member)
    have separate :
        Nat.Coprime (p ^ (L / p)) (∏ q ∈ rest, q ^ (L / q)) := by
      refine Nat.Coprime.pow_left _ (Nat.coprime_prod_right_iff.2 fun q member => ?_)
      exact Nat.Coprime.pow_right _
        ((Nat.coprime_primes prime (restPrimes q member)).2 (fun same => fresh (same ▸ member)))
    have thisPower : p ^ (L / p) ∣ L.factorial := by
      rw [prime.pow_dvd_factorial_iff (b := Nat.log p L + 2) (by omega)]
      calc
        L / p = L / p ^ 1 := by rw [pow_one]
        _ ≤ ∑ j ∈ Finset.Ico 1 (Nat.log p L + 2), L / p ^ j :=
          Finset.single_le_sum (f := fun j => L / p ^ j) (fun _ _ => Nat.zero_le _)
            (Finset.mem_Ico.2 ⟨le_rfl, by omega⟩)
    exact separate.mul_dvd_of_dvd_of_dvd thisPower (ih restPrimes)

-- Project 05 · P.M09582 · lines 57–96 · w855454 · adapted
/-- In a block of length `L`, floor powers of small primes cost at most
`L!`; one extra copy of each prime costs at most `4^k`. -/
theorem smallPrimeRadicalProductBudget {n d : ℕ} (k a L : ℕ) (coprime : n.Coprime d) :
    ∏ i ∈ Finset.Ico a (a + L), smallPrimeRadical k (n + i * d) ≤ L ^ L * 4 ^ k := by
  let indices := Finset.Ico a (a + L)
  let primes := (Finset.range k).filter Nat.Prime
  let term (i : ℕ) := n + i * d
  let positions (p : ℕ) := indices.filter fun i => p ∈ (term i).primeFactors
  have allPrime : ∀ p ∈ primes, p.Prime := fun _ member => (Finset.mem_filter.mp member).2

  -- Change only the order of multiplication: count actual prime factors,
  -- not all divisors of a possible zero term.
  have termPrimes (i : ℕ) :
      (term i).primeFactors.filter (· < k) = primes.filter (· ∈ (term i).primeFactors) := by
    ext p
    constructor
    · intro member
      obtain ⟨inSupport, belowCutoff⟩ := Finset.mem_filter.mp member
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_range.mpr belowCutoff,
          Nat.prime_of_mem_primeFactors inSupport⟩, inSupport⟩
    · intro member
      obtain ⟨listed, inSupport⟩ := Finset.mem_filter.mp member
      exact Finset.mem_filter.mpr
        ⟨inSupport, Finset.mem_range.mp (Finset.mem_filter.mp listed).1⟩
  have expandTerm (i : ℕ) :
      smallPrimeRadical k (term i) =
        ∏ p ∈ primes, if p ∈ (term i).primeFactors then p else 1 := by
    change (∏ p ∈ (term i).primeFactors.filter (· < k), p) = _
    rw [termPrimes i, Finset.prod_filter]
  have transpose :
      (∏ i ∈ indices, smallPrimeRadical k (term i)) = ∏ p ∈ primes, p ^ (positions p).card := by
    simp_rw [expandTerm]
    rw [Finset.prod_comm]
    refine Finset.prod_congr rfl fun p _ => ?_
    change (∏ i ∈ indices, if p ∈ (term i).primeFactors then p else 1) =
      p ^ (indices.filter fun i => p ∈ (term i).primeFactors).card
    rw [← Finset.prod_filter, Finset.prod_const]

  have positionCount (p : ℕ) (member : p ∈ primes) : (positions p).card ≤ L / p + 1 := by
    have subsetDivisibility : positions p ⊆ indices.filter (fun i => p ∣ term i) := by
      intro i hit
      obtain ⟨inBlock, inSupport⟩ := Finset.mem_filter.mp hit
      exact Finset.mem_filter.mpr ⟨inBlock, Nat.dvd_of_mem_primeFactors inSupport⟩
    exact (Finset.card_le_card subsetDivisibility).trans
      (cardPrimeDivisibleInProgressionInterval a L (allPrime p member) coprime)

  have floorBudget : ∏ p ∈ primes, p ^ (L / p) ≤ L ^ L :=
    (Nat.le_of_dvd (Nat.factorial_pos L) (floorPrimePowersDvdFactorial L primes allPrime)).trans
      (Nat.factorial_le_pow L)
  have extraPrimeBudget : ∏ p ∈ primes, p ≤ 4 ^ k := by
    have withinPrimorial : primes ⊆ (Finset.range (k + 1)).filter Nat.Prime := by
      intro p member
      obtain ⟨below, prime⟩ := Finset.mem_filter.mp member
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr ((Finset.mem_range.mp below).trans (Nat.lt_succ_self k)), prime⟩
    have covered : ∏ p ∈ primes, p ≤ primorial k :=
      Finset.prod_le_prod_of_subset_of_one_le withinPrimorial fun _ member _ =>
        Nat.succ_le_of_lt (Finset.mem_filter.mp member).2.pos
    exact covered.trans (primorial_le_four_pow k)

  calc
    (∏ i ∈ indices, smallPrimeRadical k (term i)) = ∏ p ∈ primes, p ^ (positions p).card :=
      transpose
    _ ≤ ∏ p ∈ primes, p ^ (L / p + 1) :=
      Finset.prod_le_prod fun p member =>
        Nat.pow_le_pow_right (allPrime p member).pos (positionCount p member)
    _ = (∏ p ∈ primes, p ^ (L / p)) * ∏ p ∈ primes, p := by
      rw [← Finset.prod_mul_distrib]
      simp only [pow_succ]
    _ ≤ L ^ L * 4 ^ k := Nat.mul_le_mul floorBudget extraPrimeBudget

end ProgressionBoundsTeaching

