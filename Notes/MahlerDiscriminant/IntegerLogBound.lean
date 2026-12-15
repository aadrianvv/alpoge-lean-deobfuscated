module

public import Notes.MahlerDiscriminant.Proof
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.PosLog
import Mathlib.NumberTheory.MahlerMeasure
import Mathlib.Tactic.Ring

/-!
Project 05, P.M74247, lines 89–128. Carry the discriminant of a positive-degree
integer polynomial to ℂ and use the preceding complex discriminant bound.
Clamping the absolute discriminant at 1 lets us take a logarithm uniformly.
-/

public section

open Polynomial

namespace MahlerDiscriminantTeaching

-- Project 05 · P.M74247 · lines 89–103 · w240948 · adapted
/-- The discriminant of a positive-degree integer polynomial is preserved by
mapping its coefficients to ℂ. No monicity is assumed. -/
private theorem discriminantIntCastToComplex {g : ℤ[X]} (degreePos : 0 < g.natDegree) :
    (g.map (Int.castRingHom ℂ)).discr = (g.discr : ℂ) := by
  let ι := Int.castRingHom ℂ
  let f := g.map ι
  let d := g.natDegree
  let sign : ℂ := (-1 : ℂ) ^ (d * (d - 1) / 2)
  let commonFactor : ℂ := sign * ι g.leadingCoeff
  have castInjective : Function.Injective ι := RingHom.injective_int _
  have degreeSame : f.natDegree = d := natDegree_map_eq_of_injective castInjective g
  have leadingSame : f.leadingCoeff = ι g.leadingCoeff :=
    leadingCoeff_map_of_injective castInjective g
  have complexDegreePos : 0 < f.natDegree := by rw [degreeSame]; exact degreePos

  -- Compute the same resultant before and after mapping coefficients.
  have mapResultant :
      resultant f f.derivative d (d - 1) = ι (resultant g g.derivative d (d - 1)) := by
    change resultant (g.map ι) (derivative (g.map ι)) d (d - 1) = _
    rw [derivative_map, resultant_map_map]
  have complexFormula : resultant f f.derivative d (d - 1) = commonFactor * f.discr := by
    have formula := resultant_deriv (f := f) (natDegree_pos_iff_degree_pos.mp complexDegreePos)
    rw [degreeSame, leadingSame] at formula
    exact formula
  have integerFormula :
      ι (resultant g g.derivative d (d - 1)) = commonFactor * ι g.discr := by
    rw [resultant_deriv (natDegree_pos_iff_degree_pos.mp degreePos)]
    simp only [map_mul, map_pow, map_neg, map_one, commonFactor, sign, d]
  have factorNonzero : commonFactor ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ (neg_ne_zero.2 (one_ne_zero : (1 : ℂ) ≠ 0)))
      (Int.cast_ne_zero.2 (leadingCoeff_ne_zero.2 (ne_zero_of_natDegree_gt degreePos)))
  exact mul_left_cancel₀ factorNonzero (complexFormula.symm.trans (mapResultant.trans integerFormula))

-- Project 05 · P.M74247 · lines 105–128 · w603515 · adapted
/-- The complex discriminant estimate gives the original logarithmic bound for
integer polynomials, including those with zero discriminant. -/
theorem integerLogDiscriminantLeMahler :
    ∀ g : ℤ[X], 1 ≤ g.natDegree →
      Real.log |(g.discr : ℝ)| ≤ g.natDegree * ((g.natDegree : ℝ) - 1) * Real.log 2 +
        (2 * (g.natDegree : ℝ) - 2) * Real.log (g.map (Int.castRingHom ℂ)).mahlerMeasure := by
  intro g degreeAtLeastOne
  let f := g.map (Int.castRingHom ℂ)
  let d := g.natDegree
  let D : ℝ := |(g.discr : ℝ)|
  let M := f.mahlerMeasure
  let upper : ℝ := (2 : ℝ) ^ (d * (d - 1)) * M ^ (2 * (d - 1))
  have degreePos : 0 < g.natDegree := degreeAtLeastOne
  have degreeSame : f.natDegree = d := natDegree_map_eq_of_injective (RingHom.injective_int _) g
  have complexDegreePos : 0 < f.natDegree := by rw [degreeSame]; exact degreePos
  have measureAtLeastOne : 1 ≤ M := one_le_mahlerMeasure_of_ne_zero (ne_zero_of_natDegree_gt degreePos)

  -- The complex estimate supplies D ≤ upper, and integrality ensures 1 ≤ upper.
  have transportDiscriminant : f.discr = (g.discr : ℂ) :=
    discriminantIntCastToComplex degreePos
  have discriminantLeUpper : D ≤ upper := by
    have complexBound := normDiscriminantLeMahlerPower f complexDegreePos
    rw [transportDiscriminant, Complex.norm_intCast, degreeSame] at complexBound
    exact complexBound
  have upperAtLeastOne : 1 ≤ upper :=
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ (one_le_two : (1 : ℝ) ≤ 2))
      (one_le_pow₀ measureAtLeastOne)
  have clampedLeUpper : max 1 D ≤ upper := max_le upperAtLeastOne discriminantLeUpper
  have clampedPos : 0 < max 1 D := one_pos.trans_le (le_max_left 1 D)

  -- Positive log absorbs the case D = 0 without a separate estimate.
  change Real.log D ≤ (d : ℝ) * ((d : ℝ) - 1) * Real.log 2 +
    (2 * (d : ℝ) - 2) * Real.log M
  calc
    Real.log D ≤ Real.posLog D := le_max_right _ _
    _ = Real.log (max 1 D) := Real.posLog_eq_log_max_one (abs_nonneg _)
    _ ≤ Real.log upper := Real.log_le_log clampedPos clampedLeUpper
    _ = _ := by
      have castDrop : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by
        rw [Nat.cast_sub (show 1 ≤ d from degreeAtLeastOne), Nat.cast_one]
      have twoPowerNonzero : (2 : ℝ) ^ (d * (d - 1)) ≠ 0 := pow_ne_zero _ two_ne_zero
      have measurePowerNonzero : M ^ (2 * (d - 1)) ≠ 0 :=
        pow_ne_zero _ (one_pos.trans_le measureAtLeastOne).ne'
      change Real.log ((2 : ℝ) ^ (d * (d - 1)) * M ^ (2 * (d - 1))) = _
      rw [Real.log_mul twoPowerNonzero measurePowerNonzero, Real.log_pow, Real.log_pow]
      simp only [Nat.cast_mul, castDrop, Nat.cast_ofNat]
      ring

end MahlerDiscriminantTeaching
