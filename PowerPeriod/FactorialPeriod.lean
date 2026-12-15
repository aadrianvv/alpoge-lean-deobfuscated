import P.Roth.E.ExponentialZeroSetsAndPrimePowerSystems

/-!
# A uniform factorial period for integer powers modulo small moduli

Once the exponent reaches F, adding a multiple of F! preserves the power
modulo every nonzero integer modulus of absolute value at most F.

At a prime power p^k dividing the modulus, either p divides the base, in
which case the power is already zero modulo p^k, or the base is a unit.
In the unit case, the totient of p^k lies between 1 and F and hence divides
F!, so Euler's theorem supplies the period. The natural-number induction
glues the divisibility statements for coprime factors.

Source: [project-03 P.M51177, lines 8–64](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-03/src/P/M51177.lean#L8-L64).
Both original theorem types are preserved. The unit proof uses Mathlib's
prime-power unit criterion instead of rebuilding a modular inverse from a
Bézout identity. The reversible reading is `Edition/P/Roth/P/PowerPeriodicityModuloSmallInteger.lean`.
-/

namespace PowerPeriodTeaching

open ArithmeticCore.Roth2.Subspace2

-- Project 03 · P.M51177 · lines 22–34 · adapted
private theorem intCastUnitAtPrimePower {q : ℤ} {p k : ℕ}
    (prime : p.Prime) (positivePower : 0 < k) (notDividesBase : ¬ (p : ℤ) ∣ q) :
    IsUnit (q : ZMod (p ^ k)) := by
  have notDividesMagnitude : ¬ p ∣ q.natAbs :=
    fun divides => notDividesBase (Int.natCast_dvd.2 divides)
  have magnitudeUnit : IsUnit (q.natAbs : ZMod (p ^ k)) :=
    (ZMod.isUnit_natCast_iff_not_dvd_pow prime positivePower).2 notDividesMagnitude
  have absoluteUnit : IsUnit ((|q| : ℤ) : ZMod (p ^ k)) := by
    simpa only [Int.abs_eq_natAbs, Int.cast_natCast] using magnitudeUnit
  rcases le_or_gt 0 q with nonnegative | negative
  · simpa only [abs_of_nonneg nonnegative] using absoluteUnit
  · simpa only [abs_of_neg negative, Int.cast_neg, IsUnit.neg_iff] using absoluteUnit

-- Project 03 · P.M51177 · lines 14–43 · adapted
private theorem primePowerDividesFactoredDifference (q : ℤ) (F n t : ℕ)
    (pastBurnIn : F ≤ n) {p k : ℕ} (prime : p.Prime) (positivePower : 0 < k)
    (powerLeF : p ^ k ≤ F) :
    ((p ^ k : ℕ) : ℤ) ∣ q ^ n * (q ^ (t * F.factorial) - 1) := by
  by_cases dividesBase : (p : ℤ) ∣ q
  · -- The first factor is already zero modulo p^k.
    have enoughPowers : k ≤ n := ((Nat.lt_pow_self prime.one_lt).le.trans powerLeF).trans pastBurnIn
    have dividesFirstFactor : ((p ^ k : ℕ) : ℤ) ∣ q ^ n := by
      push_cast
      exact (pow_dvd_pow_of_dvd dividesBase k).trans (pow_dvd_pow q enoughPowers)
    exact dividesFirstFactor.mul_right _
  · -- The unit factor has a period dividing the factorial step.
    have baseUnit := intCastUnitAtPrimePower prime positivePower dividesBase
    have eulerPower : (q : ZMod (p ^ k)) ^ (p ^ k).totient = 1 := by
      have eulerOnUnits := ZMod.pow_totient baseUnit.unit
      rw [Units.ext_iff, Units.val_pow_eq_pow_val, IsUnit.unit_spec, Units.val_one] at eulerOnUnits
      exact eulerOnUnits
    have totientDividesFactorial : (p ^ k).totient ∣ F.factorial :=
      Nat.dvd_factorial (Nat.totient_pos.mpr (pow_pos prime.pos k)) ((Nat.totient_le _).trans powerLeF)
    have totientDividesStep : (p ^ k).totient ∣ t * F.factorial :=
      totientDividesFactorial.mul_left t
    obtain ⟨stepCount, stepEquation⟩ := totientDividesStep
    have dividesSecondFactor : ((p ^ k : ℕ) : ℤ) ∣ q ^ (t * F.factorial) - 1 := by
      rw [← CharP.intCast_eq_zero_iff (ZMod (p ^ k)) (p ^ k), stepEquation, pow_mul]
      push_cast
      rw [eulerPower, one_pow, sub_self]
    exact dividesSecondFactor.mul_left _

-- Project 03 · P.M51177 · lines 8–51 · adapted
private theorem smallNaturalModulusDividesFactoredDifference (q : ℤ) (F n t : ℕ) (pastBurnIn : F ≤ n) :
    ∀ m : ℕ, m ≠ 0 → m ≤ F → (m : ℤ) ∣ q ^ n * (q ^ (t * F.factorial) - 1) := by
  intro m
  induction m using Nat.recOnPosPrimePosCoprime with
  | zero =>
    intro nonzero _
    exact (nonzero rfl).elim
  | one =>
    intro _ _
    exact_mod_cast one_dvd _
  | prime_pow p k prime positivePower =>
    intro _ powerLeF
    exact primePowerDividesFactoredDifference q F n t pastBurnIn prime positivePower powerLeF
  | coprime a b aGtOne bGtOne coprime ihA ihB =>
    intro _ productLeF
    have aLeF : a ≤ F := (Nat.le_mul_of_pos_right a (by omega)).trans productLeF
    have bLeF : b ≤ F := (Nat.le_mul_of_pos_left b (by omega)).trans productLeF
    push_cast
    exact (Nat.isCoprime_iff_coprime.mpr coprime).mul_dvd (ihA (by omega) aLeF) (ihB (by omega) bLeF)

-- Project 03 · P.M51177 · lines 53–64 · adapted
/-- Modulo a nonzero integer of size at most F, the powers after F have period F!. -/
theorem factorialStepPreservesIntegerPowers : FactorialPeriodPowerCongruence := by
  intro q modulus F nonzeroModulus modulusAbsLeF n t pastBurnIn
  have modulusMagnitudeLeF : modulus.natAbs ≤ F := by
    rw [Int.abs_eq_natAbs] at modulusAbsLeF
    exact_mod_cast modulusAbsLeF
  have dividesFactored :=
    smallNaturalModulusDividesFactoredDifference q F n t pastBurnIn modulus.natAbs
      (Int.natAbs_ne_zero.mpr nonzeroModulus) modulusMagnitudeLeF
  rw [Int.natCast_dvd] at dividesFactored
  have factorDifference :
      q ^ (n + t * F.factorial) - q ^ n = q ^ n * (q ^ (t * F.factorial) - 1) := by
    rw [pow_add, mul_sub, mul_one]
  rw [factorDifference]
  exact Int.natAbs_dvd_natAbs.mp dividesFactored

end PowerPeriodTeaching
