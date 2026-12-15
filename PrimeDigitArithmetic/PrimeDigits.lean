import Mathlib.Algebra.Ring.Periodic
import Mathlib.Data.Nat.Choose.Dvd
import Mathlib.Data.Nat.Choose.Lucas
import Mathlib.RingTheory.Binomial

/-!
# Remove prime-power digits from an integer binomial index

For lower index `p^j * i`, work with the nonnegative residue of the top
index modulo `p^(j+i)`. After dividing the top index by `p^j`,
the residue becomes the residue of the quotient modulo `p^i`.
These are exactly the two periods needed to use natural-number Lucas
reduction, including for a negative top index.

Source: P.M49038:40–53 (projects 06 and 13). The two supporting facts,
periodicity and natural-number digit removal, follow P.M49038:10–21
and 29–38.
-/

namespace PrimeDigitTeaching

variable (K : Type) [Field K] (p : ℕ) [Fact p.Prime] [CharP K p]

/-- In Vandermonde's sum, only the term with second index zero survives. -/
private theorem choosePrimePowerPeriod {J n : ℕ} (small : n < p ^ J) :
    Function.Periodic (fun m : ℤ => ((Ring.choose m n : ℤ) : K)) (p ^ J : ℕ) := by
  intro m
  change ((Ring.choose (m + (p ^ J : ℕ)) n : ℤ) : K) = ((Ring.choose m n : ℤ) : K)
  rw [Ring.add_choose_eq n (Commute.all _ _), Int.cast_sum, Finset.sum_eq_single (n, 0)]
  · simp
  · rintro ⟨a, b⟩ hab notMain
    have indicesSum : a + b = n := by simpa using hab
    have bNonzero : b ≠ 0 := by
      rintro rfl
      exact notMain (by simpa using indicesSum)
    have divisible : p ∣ (p ^ J).choose b :=
      (Fact.out : p.Prime).dvd_choose_pow bNonzero (by omega)
    rw [Ring.choose_natCast, Int.cast_mul, Int.cast_natCast,
      (CharP.cast_eq_zero_iff K p _).2 divisible, mul_zero]
  · simp

private theorem castNatChooseDropDigits (m j i : ℕ) :
    ((m.choose (p ^ j * i) : ℕ) : K) = ((m / p ^ j).choose i : ℕ) := by
  induction j generalizing m with
  | zero => simp
  | succ j ih =>
    rw [(CharP.natCast_eq_natCast K p).2 Choose.choose_modEq_choose_mod_mul_choose_div_nat,
      pow_succ', mul_assoc, Nat.mul_mod_right, Nat.choose_zero_right, one_mul,
      Nat.mul_div_cancel_left _ (Fact.out : p.Prime).pos, ih, Nat.div_div_eq_div_mul]

private theorem periodicAtRemainder {Y : Type} {f : ℤ → Y} {period : ℤ}
    (isPeriodic : Function.Periodic f period) (m : ℤ) :
    f m = f (m % period) := by
  calc
    f m = f (m % period + (m / period) * period) :=
      congrArg f (Int.emod_add_ediv_mul m period).symm
    _ = f (m % period) := (isPeriodic.int_mul (m / period)) (m % period)

/-- Divide the remainder decomposition by the first factor of the period. -/
private theorem quotientOfRemainder (m a b : ℤ) (aPositive : 0 < a) :
    (m % (a * b)) / a = (m / a) % b := by
  have divided := congrArg (fun x : ℤ => x / a) (Int.emod_add_mul_ediv m (a * b))
  change (m % (a * b) + (a * b) * (m / (a * b))) / a = m / a at divided
  rw [mul_assoc, Int.add_mul_ediv_left _ _ aPositive.ne',
    ← Int.ediv_ediv_of_nonneg aPositive.le] at divided
  exact add_right_cancel (divided.trans (Int.emod_add_mul_ediv (m / a) b).symm)

/-- Lucas reduction for an integer top index and a lower index divisible
by `p^j`. Both sides are compared on their canonical nonnegative residues. -/
theorem castIntChooseDropDigits (m : ℤ) (j i : ℕ) :
    ((Ring.choose m (p ^ j * i) : ℤ) : K) =
      ((Ring.choose (m / (p ^ j : ℕ)) i : ℤ) : K) := by
  have pPositive : 0 < p := (Fact.out : p.Prime).pos
  have smallI : i < p ^ i := Nat.lt_pow_self (Fact.out : p.Prime).one_lt
  have smallLower : p ^ j * i < p ^ (j + i) := by
    rw [pow_add]
    exact Nat.mul_lt_mul_of_pos_left smallI (pow_pos pPositive j)
  let a : ℤ := (p ^ j : ℕ)
  let b : ℤ := (p ^ i : ℕ)
  let r : ℤ := m % (a * b)
  have aPositive : 0 < a := by
    change (0 : ℤ) < ((p ^ j : ℕ) : ℤ)
    exact_mod_cast pow_pos pPositive j
  have bPositive : 0 < b := by
    change (0 : ℤ) < ((p ^ i : ℕ) : ℤ)
    exact_mod_cast pow_pos pPositive i
  have largePeriod : ((p ^ (j + i) : ℕ) : ℤ) = a * b := by
    change ((p ^ (j + i) : ℕ) : ℤ) = ((p ^ j : ℕ) : ℤ) * ((p ^ i : ℕ) : ℤ)
    exact_mod_cast pow_add p j i
  have rNonnegative : 0 ≤ r := Int.emod_nonneg _ (mul_pos aPositive bPositive).ne'
  obtain ⟨rNat, hrNat⟩ := Int.eq_ofNat_of_zero_le rNonnegative
  calc
    _ = ((Ring.choose r (p ^ j * i) : ℤ) : K) := by
      simpa only [r, ← largePeriod] using
        periodicAtRemainder (choosePrimePowerPeriod K p smallLower) m
    _ = ((Ring.choose (r / a) i : ℤ) : K) := by
      rw [hrNat]
      change ((Ring.choose (rNat : ℤ) (p ^ j * i) : ℤ) : K) =
        ((Ring.choose ((rNat : ℤ) / ((p ^ j : ℕ) : ℤ)) i : ℤ) : K)
      rw [← Int.natCast_ediv, Ring.choose_natCast, Ring.choose_natCast]
      simpa only [Int.cast_natCast] using castNatChooseDropDigits K p rNat j i
    _ = _ := by
      rw [show r / a = (m / a) % b from quotientOfRemainder m a b aPositive]
      exact (periodicAtRemainder (choosePrimePowerPeriod K p smallI) (m / a)).symm

end PrimeDigitTeaching
