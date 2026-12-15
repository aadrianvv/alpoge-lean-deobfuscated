import P.Roth.S.SkolemProblemSpecifications
import P.Roth.N.NumberFieldTorsionOrderBound
import Notes.SkolemClassIndexCutoff.Proof

/-!
A sufficiently late zero in one residue class forces that whole class
to vanish. The period kills roots of unity, so the stipulated grouping
theorem applies in the class. If any grouped summands survive, the
already proved nonempty cutoff contradicts the late zero.

Source: project 03, `P.M28172` 10–16 and 25–45.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section

namespace SkolemZeroTeaching

open ArithmeticCore.Roth2.Subspace2
open NumberField Polynomial

-- Project 03 · P.M28172 · lines 10–16 · w807252
private theorem torsionBudgetMonotone : Monotone torsionBound2 := by
  intro small large degreeBound
  by_cases largeIsZero : large = 0
  · have smallIsZero : small = 0 := Nat.eq_zero_of_le_zero (largeIsZero ▸ degreeBound)
    simp [largeIsZero, smallIsZero]
  have baseBound : 2 * small ≤ 2 * large := Nat.mul_le_mul_left 2 degreeBound
  have baseAtLeastOne : 1 ≤ 2 * large := by omega
  change (2 * small) ^ (small + 1) ≤ (2 * large) ^ (large + 1)
  calc
    _ ≤ (2 * large) ^ (small + 1) := Nat.pow_le_pow_left baseBound _
    _ ≤ _ := Nat.pow_le_pow_right baseAtLeastOne (Nat.succ_le_succ degreeBound)

-- Project 03 · P.M28172 · lines 27–33
/-- The selected period is a multiple of an exponent that kills all the
roots of unity in the coefficient field. -/
private theorem residuePeriodKillsFieldTorsion (K : Type) [Field K] [NumberField K]
    (order : ℕ) (boundedDegree : Module.finrank ℚ K ≤ order.factorial) :
    ∀ ζ : K, (∃ k : ℕ, 0 < k ∧ ζ ^ k = 1) → ζ ^ skolemResiduePeriod order = 1 := by
  obtain ⟨annihilator, positiveAnnihilator, withinFieldBudget, killsTorsion⟩ :=
    exists_bounded_torsion_exponent K
  have withinPeriodBudget : annihilator ≤ torsionBound2 order.factorial :=
    withinFieldBudget.trans (torsionBudgetMonotone boundedDegree)
  have dividesPeriod : annihilator ∣ skolemResiduePeriod order :=
    Nat.dvd_factorial positiveAnnihilator withinPeriodBudget
  intro ζ finiteOrder
  obtain ⟨quotient, periodFormula⟩ := dividesPeriod
  calc
    ζ ^ skolemResiduePeriod order = (ζ ^ annihilator) ^ quotient := by
      simp only [periodFormula, pow_mul]
    _ = 1 := by simp only [killsTorsion ζ finiteOrder, one_pow]

-- Project 03 · P.M28172 · lines 40–45
private theorem groupedCoefficientRadiusAtLeastOne {order : ℕ} (size : ℕ)
    (positiveOrder : 0 < order) : (1 : ℝ) ≤ zeroThreshold order size := by
  have positivePeriod : 0 < skolemResiduePeriod order := Nat.factorial_pos _
  have positiveInitialRadius : 0 < polyCoeffBound order size := by
    unfold polyCoeffBound
    positivity
  have positiveGroupedRadius : 0 < zeroThreshold order size := by
    change 0 < zeroSetConst order size (skolemResiduePeriod order) (polyCoeffBound order size)
    unfold zeroSetConst
    positivity
  have integralRadius : 1 ≤ zeroThreshold order size := Nat.one_le_iff_ne_zero.mpr positiveGroupedRadius.ne'
  exact_mod_cast integralRadius

-- Project 03 · P.M28172 · lines 25–45 · first part of w366719
/-- The exact residue-collapse implication. The leading two input
propositions stay in the original interface; the pinned nonempty
cutoff already proves their needed instances. -/
theorem recurrenceZeroCollapsesWithinResidue : ExpPolyResidueCollapseReduction := by
  intro A C _integerRootBound _heightFromHouse groupOnResidue exponentialBound discriminantBound
    K _ _ order size rootCount roots polynomials fieldDegreeBounded rootCountBounded distinctRoots
    nonzeroRoots rootsBounded generates degreesBounded coefficientsBounded
    residue lateIndex residueInRange late lateZero queryIndex
  have expandedExponentialBound : SkolemClassIndexCutoffData.ExponentialPolynomialZeroBounds A := exponentialBound
  have expandedDiscriminantBound : CubicDiscriminantTeaching.GeneratorDiscriminantBounds C := discriminantBound
  let period := skolemResiduePeriod order
  have positivePeriod : 0 < period := Nat.factorial_pos _
  have killsTorsion := residuePeriodKillsFieldTorsion K order fieldDegreeBounded
  obtain ⟨groupCount, groupedBases, groupedPolynomials, groupCountBounded, nondegenerate,
      groupedPolynomialsNonzero, groupedDegreesBounded, groupedBasesBounded, groupedCoefficientsBounded,
      groupValue⟩ :=
    groupOnResidue K order size period (polyCoeffBound order size) rootCount roots polynomials
      rootCountBounded distinctRoots nonzeroRoots rootsBounded degreesBounded coefficientsBounded
      positivePeriod killsTorsion residue residueInRange
  calc
    _ = exponentialPolynomialValue groupedBases groupedPolynomials queryIndex := groupValue queryIndex
    _ = 0 := by
      by_cases emptyFamily : groupCount = 0
      · subst groupCount
        simp [exponentialPolynomialValue]
      · have positiveCount : 0 < groupCount := Nat.pos_of_ne_zero emptyFamily
        have positiveOrder : 0 < order := positiveCount.trans_le (groupCountBounded.trans rootCountBounded)
        have radiusAtLeastOne := groupedCoefficientRadiusAtLeastOne size positiveOrder
        have lateGroupedZero : exponentialPolynomialValue groupedBases groupedPolynomials lateIndex = 0 :=
          (groupValue lateIndex).symm.trans lateZero
        exact (lateZeroImpossibleForNonemptyGroupedForm A C expandedExponentialBound expandedDiscriminantBound
          K order size rootCount groupCount roots groupedBases groupedPolynomials
          fieldDegreeBounded rootCountBounded groupCountBounded nondegenerate rootsBounded generates
          positiveCount groupedPolynomialsNonzero groupedDegreesBounded groupedBasesBounded
          radiusAtLeastOne groupedCoefficientsBounded lateIndex late lateGroupedZero).elim

end SkolemZeroTeaching
