module

public import Mathlib.Algebra.CharZero.Infinite
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.NumberTheory.NumberField.Basic
public import Mathlib.RingTheory.RamificationInertia.Inertia
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Changing the base of a logarithmic prime-power term

The residue field degree supplies a positive exponent in the norm formula.
For equal natural powers, treat the complex power and the logarithmic
weight separately: the former has a common base, the latter a common log.
-/

namespace PrimePowerDirichletWeightTeaching

open NumberField IsDedekindDomain

-- project-zeros · P.M21374 · lines 15–19 · adapted
theorem rationalPrimeBelowUnique {K : Type} [Field K] [NumberField K]
    {w : HeightOneSpectrum (𝓞 K)} {v v' : HeightOneSpectrum (𝓞 ℚ)}
    (first : w.asIdeal.comap (algebraMap (𝓞 ℚ) (𝓞 K)) = v.asIdeal)
    (second : w.asIdeal.comap (algebraMap (𝓞 ℚ) (𝓞 K)) = v'.asIdeal) : v = v' := by
  apply HeightOneSpectrum.ext
  calc
    v.asIdeal = w.asIdeal.comap (algebraMap (𝓞 ℚ) (𝓞 K)) := first.symm
    _ = v'.asIdeal := second

-- project-zeros · P.M21374 · lines 21–31 · adapted
/-- The witness is the (positive) degree of the residue-field extension. -/
theorem normIsPositiveRationalNormPower {K : Type} [Field K] [NumberField K]
    (w : HeightOneSpectrum (𝓞 K)) (p : HeightOneSpectrum (𝓞 ℚ))
    (contractsTo : w.asIdeal.comap (algebraMap (𝓞 ℚ) (𝓞 K)) = p.asIdeal) :
    ∃ f : ℕ, 1 ≤ f ∧ Ideal.absNorm w.asIdeal = Ideal.absNorm p.asIdeal ^ f := by
  let _ : w.asIdeal.IsPrime := w.isPrime
  let _ : w.asIdeal.LiesOver p.asIdeal := ⟨contractsTo.symm⟩
  let _ : Module.Finite (𝓞 ℚ) (𝓞 K) := Module.Finite.right ℤ (𝓞 ℚ) (𝓞 K)
  let degree := w.asIdeal.inertiaDeg (𝓞 ℚ)
  have degreePositive : 0 < degree := Ideal.inertiaDeg_pos w.asIdeal (𝓞 ℚ)
  have residueCardinality :
      Ideal.absNorm p.asIdeal ^ degree = Ideal.absNorm w.asIdeal :=
    Ideal.absNorm_pow_inertiaDeg p.asIdeal w.asIdeal
  exact ⟨degree, degreePositive, residueCardinality.symm⟩

-- project-zeros · P.M21374 · lines 50–54 · adapted
/-- Move a natural exponent into the base before taking a complex power. -/
private theorem complexPowerAtNaturalPower (base exponent : ℕ) (s : ℂ) :
    (base : ℂ) ^ (-(((exponent : ℂ) + 1) * s)) =
      ((base ^ (exponent + 1) : ℕ) : ℂ) ^ (-s) := by
  have moveMinus : -(((exponent : ℂ) + 1) * s) = ((exponent + 1 : ℕ) : ℂ) * (-s) := by
    push_cast
    ring
  rw [moveMinus, Complex.natCast_cpow_natCast_mul, Nat.cast_pow]

-- project-zeros · P.M21374 · lines 38–46 · adapted
private theorem weightedLogOfEqualNaturalPowers {a b j n : ℕ} (aGeTwo : 2 ≤ a)
    (bGeTwo : 2 ≤ b) (samePower : a ^ (j + 1) = b ^ (n + 1)) :
    ((j + 1 : ℕ) : ℂ) * Complex.log (a : ℂ) =
      ((n + 1 : ℕ) : ℂ) * Complex.log (b : ℂ) := by
  have realLogs := congrArg (fun m : ℕ => Real.log (m : ℝ)) samePower
  rw [Nat.cast_pow, Nat.cast_pow, Real.log_pow, Real.log_pow] at realLogs
  have aNonnegative : (0 : ℝ) ≤ a := by exact_mod_cast (show 0 ≤ a from Nat.zero_le 2 |>.trans aGeTwo)
  have bNonnegative : (0 : ℝ) ≤ b := by exact_mod_cast (show 0 ≤ b from Nat.zero_le 2 |>.trans bGeTwo)
  have castLogs := congrArg (fun z : ℝ => (z : ℂ)) realLogs
  simpa only [Complex.ofReal_mul, Complex.ofReal_natCast,
    Complex.ofReal_log aNonnegative, Complex.ofReal_log bNonnegative] using castLogs

-- project-zeros · P.M21374 · lines 33–60 · adapted
/-- Equal prime powers give the same Dirichlet term after rescaling its log weight. -/
theorem logarithmicTermOfEqualNaturalPowers (a b j n : ℕ) (aGeTwo : 2 ≤ a)
    (bGeTwo : 2 ≤ b) (samePower : a ^ (j + 1) = b ^ (n + 1)) (x s : ℂ) :
    ((n + 1 : ℕ) : ℂ) * (x / ((j + 1 : ℕ) : ℂ)) * Complex.log (b : ℂ) *
        (b : ℂ) ^ (-(((n : ℂ) + 1) * s)) =
      x * Complex.log (a : ℂ) * (a : ℂ) ^ (-(((j : ℂ) + 1) * s)) := by
  have sameComplexPower :
      (b : ℂ) ^ (-(((n : ℂ) + 1) * s)) = (a : ℂ) ^ (-(((j : ℂ) + 1) * s)) := by
    rw [complexPowerAtNaturalPower b n s, complexPowerAtNaturalPower a j s, samePower]
  have sameLog := weightedLogOfEqualNaturalPowers aGeTwo bGeTwo samePower
  have positiveIndexNonzero : ((j + 1 : ℕ) : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.succ_ne_zero j)
  have adjustedLog :
      ((n + 1 : ℕ) : ℂ) * Complex.log (b : ℂ) / ((j + 1 : ℕ) : ℂ) =
        Complex.log (a : ℂ) :=
    (div_eq_iff positiveIndexNonzero).2 (sameLog.symm.trans (mul_comm _ _))
  have sameWeight :
      ((n + 1 : ℕ) : ℂ) * (x / ((j + 1 : ℕ) : ℂ)) * Complex.log (b : ℂ) =
        x * Complex.log (a : ℂ) := by
    calc
      _ = x * (((n + 1 : ℕ) : ℂ) * Complex.log (b : ℂ) / ((j + 1 : ℕ) : ℂ)) := by ring
      _ = _ := congrArg (x * ·) adjustedLog
  rw [sameWeight, sameComplexPower]

end PrimePowerDirichletWeightTeaching
