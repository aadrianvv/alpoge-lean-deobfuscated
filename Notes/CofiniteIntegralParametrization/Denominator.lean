import Mathlib.RingTheory.Localization.Integral
import Mathlib.RingTheory.Polynomial.RationalRoot

/-!
Clear the coefficients of a nonconstant rational polynomial once. For
each integer value, subtract its corresponding integer constant from
the cleared polynomial. Each rational input is now a root of an
integer polynomial with the same leading coefficient.
-/

set_option autoImplicit false

open Polynomial
open scoped Polynomial

namespace IntegralValueDenominators

/-- If the denominator divides an integer, multiplying by that integer clears it. -/
private theorem multiplyByDenominatorMultiple {τ : ℚ} {a : ℤ}
    (denominatorDivides : (IsFractionRing.den ℤ τ : ℤ) ∣ a) :
    ∃ t : ℤ, (t : ℚ) = (a : ℚ) * τ := by
  obtain ⟨k, aFactor⟩ := denominatorDivides
  have denominatorNonzero : ((IsFractionRing.den ℤ τ : ℤ) : ℚ) ≠ 0 := by
    exact_mod_cast nonZeroDivisors.ne_zero (IsFractionRing.den ℤ τ).2
  have canonicalFraction := IsFractionRing.mk'_num_den' ℤ τ
  simp only [algebraMap_int_eq, eq_intCast] at canonicalFraction
  have numeratorAsProduct :
      (IsFractionRing.num ℤ τ : ℚ) = τ * ((IsFractionRing.den ℤ τ : ℤ) : ℚ) :=
    (div_eq_iff denominatorNonzero).mp canonicalFraction
  refine ⟨IsFractionRing.num ℤ τ * k, ?_⟩
  rw [aFactor]
  push_cast
  rw [numeratorAsProduct]
  ring

private theorem integerLevelGivesRoot {w : ℚ[X]} {P : ℤ[X]} {b m : ℤ} {τ : ℚ}
    (cleared : P.map (algebraMap ℤ ℚ) = b • w) (value : w.eval τ = m) :
    aeval τ (P - C (b * m)) = 0 := by
  have scaledValue : aeval τ P = ((b * m : ℤ) : ℚ) := by
    rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map, cleared, Polynomial.eval_smul, value]
    simp
  simp [scaledValue]

private theorem levelDoesNotChangeLeadingCoefficient {P : ℤ[X]}
    (nonconstant : 0 < P.natDegree) (m : ℤ) :
    (P - C m).leadingCoeff = P.leadingCoeff := by
  apply leadingCoeff_sub_of_degree_lt
  apply lt_of_le_of_lt degree_C_le
  rw [degree_eq_natDegree (ne_zero_of_natDegree_gt nonconstant)]
  exact_mod_cast nonconstant

-- Project 07 · P.M77986 · lines 47–84 · adapted

/-- One fixed nonzero scale clears all rational inputs at which w takes integer values. -/
theorem existsUniformDenominator (w : ℚ[X]) (nonconstant : 0 < w.natDegree) :
    ∃ a : ℚ, a ≠ 0 ∧ ∀ (τ : ℚ) (m : ℤ), w.eval τ = m →
      ∃ t : ℤ, (t : ℚ) = a * τ := by
  classical
  let P := IsLocalization.integerNormalization (nonZeroDivisors ℤ) w
  obtain ⟨b, bDenominator, cleared⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors ℤ) w
  have bNonzero : b ≠ 0 := nonZeroDivisors.ne_zero bDenominator
  have PDegree : P.natDegree = w.natDegree := by
    have mappedDegrees := congrArg natDegree cleared
    rw [natDegree_map_eq_of_injective (algebraMap ℤ ℚ).injective_int,
      Polynomial.natDegree_smul _ bNonzero] at mappedDegrees
    exact mappedDegrees
  have PNonconstant : 0 < P.natDegree := PDegree.symm ▸ nonconstant
  have leadingNonzero : P.leadingCoeff ≠ 0 :=
    leadingCoeff_ne_zero.mpr (ne_zero_of_natDegree_gt PNonconstant)
  -- This choice is made before either the input τ or the integer value m is known.
  refine ⟨(P.leadingCoeff : ℚ), by exact_mod_cast leadingNonzero, ?_⟩
  intro τ m value
  have root : aeval τ (P - C (b * m)) = 0 := integerLevelGivesRoot cleared value
  have denominatorDivides := den_dvd_of_is_root root
  rw [levelDoesNotChangeLeadingCoefficient PNonconstant (b * m)] at denominatorDivides
  exact multiplyByDenominatorMultiple denominatorDivides

end IntegralValueDenominators
