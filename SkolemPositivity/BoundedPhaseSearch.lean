import P.Roth.C.CriticalClassNegativeSearch

/-!
# A bounded search for a negative critical phase

Write the unit-circle ratio as `rotation ^ m / target = exp (θ * I)`.
A coprime Dirichlet approximation supplies a denominator `q`. The
lower bound on the distance from `rotation ^ q` to 1 forces `q` to exceed
all the budgets in the proof. The interval-hitting theorem then supplies
an index with a small phase error.

* With a strictly negative offset, search the window `[q, 2 * q)` near
  phase zero. The offset dominates the remaining terms.
* With zero offset, search `[0, q)` on the side where the sine term is
  negative. The angle is nonzero and small enough that the target
  separation bound rules out every index below the requested start.

Source: Levent Alpöge, Anonymous and Claude, project-03, P.M43685.
This adaptation keeps the types of lines 13–25 and 177–299. It names
the budgets, splits the interval searches by their sign requirements,
and shows explicitly how the separation bounds give the index bounds.
The reversible reading is `Edition/P/Roth/C/CriticalClassNegativeSearch.lean`.
It still supplies the search bound (source lines 10–11), the chord estimate
(27–29), and the two trigonometric estimates (31–97 and 99–175).
The density result starting at line 301 is outside this translation.
-/

namespace SkolemPositivityTeaching

open ArithmeticCore.Roth2.Positivity2 Complex Real

-- Project 03 · P.M43685 · lines 13–25 · adapted
/-- The argument in turns represents all natural powers, with any whole turns removed. -/
theorem unitPowersAsTurns {point : ℂ} (unitNorm : ‖point‖ = 1) :
    ∃ turns : ℝ, ∀ (m : ℕ) (wrap : ℤ),
      point ^ m = Complex.exp (↑(2 * π * (m * turns - wrap)) * I) := by
  let turns := Complex.arg point / (2 * π)
  refine ⟨turns, ?_⟩
  intro m wrap
  have pointAtItsAngle : point = Complex.exp (↑(Complex.arg point) * I) := by
    have polarForm := norm_mul_exp_arg_mul_I point
    rw [unitNorm] at polarForm
    simpa using polarForm.symm
  have piNonzero : (π : ℂ) ≠ 0 := ofReal_ne_zero.mpr pi_ne_zero
  have splitExponent : (↑(2 * π * (m * turns - wrap)) : ℂ) * I =
      m * (↑(Complex.arg point) * I) - wrap * (2 * π * I) := by
    unfold turns
    push_cast
    field_simp
  rw [splitExponent, Complex.exp_sub, exp_int_mul_two_pi_mul_I, div_one, Complex.exp_nat_mul,
    ← pointAtItsAngle]

-- Project 03 · P.M43685 · lines 177–299 · adapted
/-- Find a negative value of the critical trigonometric expression between the
requested start and the explicit search bound. -/
theorem negativeIndexInCriticalPhaseWindow
    {rotation target : ℂ} (rotationUnit : ‖rotation‖ = 1) (targetUnit : ‖target‖ = 1)
    {slope sineCoeff intercept offset : ℝ}
    {inverseSlope coefficientBound interceptBound inverseGap separation : ℕ}
    (inverseSlopePositive : 0 < inverseSlope) (slopeLower : 1 / (inverseSlope : ℝ) ≤ slope)
    (slopeUpper : slope ≤ coefficientBound) (sineCoeffUpper : |sineCoeff| ≤ coefficientBound)
    (interceptUpper : |intercept| ≤ interceptBound) (separationAtLeastOne : 1 ≤ separation)
    (torsionSeparation : ∀ q : ℕ, 0 < q → 1 / (separation : ℝ) ^ q ≤ ‖rotation ^ q - 1‖)
    (targetSeparation : ∀ m : ℕ, rotation ^ m ≠ target →
      1 / (separation : ℝ) ^ (m + 1) ≤ ‖rotation ^ m - target‖)
    (negativeOffsetOrDominantSine :
      (0 < inverseGap ∧ 1 / (inverseGap : ℝ) ≤ -offset) ∨ (offset = 0 ∧ 7 * slope ≤ |sineCoeff|))
    (start : ℕ) :
    ∃ m, start ≤ m ∧
      m ≤ criticalSearchBound start inverseSlope coefficientBound interceptBound inverseGap separation ∧
      (slope * m + intercept) * (1 - (rotation ^ m / target).re) +
        sineCoeff * (rotation ^ m / target).im + offset < 0 := by
  have inverseSlopePositiveReal : (0 : ℝ) < inverseSlope := by exact_mod_cast inverseSlopePositive
  have slopePositive : 0 < slope := lt_of_lt_of_le (by positivity) slopeLower
  have separationAtLeastOneReal : (1 : ℝ) ≤ separation := by exact_mod_cast separationAtLeastOne
  have separationPositive : (0 : ℝ) < separation := by linarith

  -- First choose lifts of the two arguments to real numbers measured in turns.
  obtain ⟨orbitTurns, powerAsExp⟩ := unitPowersAsTurns rotationUnit
  obtain ⟨targetTurns, targetPowerAsExp⟩ := unitPowersAsTurns targetUnit
  have targetAsExp : target = Complex.exp (↑(2 * π * targetTurns) * I) := by
    simpa using targetPowerAsExp 1 0
  have targetNonzero : target ≠ 0 := by
    rintro rfl
    simp at targetUnit
  let turnError (m : ℕ) (wrap : ℤ) : ℝ := (m : ℝ) * orbitTurns - wrap - targetTurns
  let angle (m : ℕ) (wrap : ℤ) : ℝ := 2 * π * turnError m wrap
  have ratioAsExp (m : ℕ) (wrap : ℤ) :
      rotation ^ m / target = Complex.exp (↑(angle m wrap) * I) := by
    rw [powerAsExp m wrap, targetAsExp, ← Complex.exp_sub]
    congr 1
    unfold angle turnError
    push_cast
    ring
  have angleMagnitude (m : ℕ) (wrap : ℤ) : |angle m wrap| = 2 * π * |turnError m wrap| := by
    unfold angle
    rw [abs_mul, abs_of_pos (show (0 : ℝ) < 2 * π by positivity)]

  -- Size requirements for q: start late enough, make the negative-offset
  -- estimate work, exclude early near-hits, and make the signed-angle estimate work.
  let offsetBudget := inverseGap * (72 * coefficientBound + 32 * interceptBound)
  let earlyIndexBudget := 16 * separation ^ start
  let exponent := start + offsetBudget + earlyIndexBudget + 18 * inverseSlope * interceptBound + 24
  let denominatorCap := 8 * separation ^ exponent
  have startBudget : start ≤ exponent := by dsimp [exponent]; omega
  have offsetPartOfBudget : offsetBudget ≤ exponent := by dsimp [exponent]; omega
  have earlyPartOfBudget : earlyIndexBudget ≤ exponent := by dsimp [exponent]; omega
  have slopePartOfBudget : 18 * inverseSlope * interceptBound + 24 ≤ exponent := by
    dsimp [exponent]
    omega
  have searchBoundIsTwiceCap :
      criticalSearchBound start inverseSlope coefficientBound interceptBound inverseGap separation =
        2 * denominatorCap := by
    unfold criticalSearchBound denominatorCap exponent offsetBudget earlyIndexBudget
    ring
  have capPositive : 0 < denominatorCap := by
    have separationPositiveNat : 0 < separation := by omega
    dsimp [denominatorCap]
    positivity
  obtain ⟨numerator, q, qPositive, qLeCap, coprime, closeApproximation⟩ :=
    dirichlet_coprime_approximation orbitTurns capPositive
  have qPositiveReal : (0 : ℝ) < q := by exact_mod_cast qPositive

  -- If q were at most the budgeted exponent, the lower bound on the chord
  -- to 1 would exceed the upper bound from the Dirichlet approximation.
  have denominatorBeyondBudget : exponent < q := by
    by_contra notBeyond
    have lowerChordEstimate : 1 / (separation : ℝ) ^ exponent ≤ ‖rotation ^ q - 1‖ := by
      have powerComparison : (separation : ℝ) ^ q ≤ (separation : ℝ) ^ exponent :=
        pow_le_pow_right₀ separationAtLeastOneReal (not_lt.mp notBeyond)
      exact (one_div_le_one_div_of_le (by positivity) powerComparison).trans
        (torsionSeparation q qPositive)
    have upperChordEstimate : ‖rotation ^ q - 1‖ ≤ 2 * π * (1 / ((denominatorCap : ℝ) + 1)) := by
      rw [powerAsExp q numerator]
      calc
        _ ≤ |2 * π * ((q : ℝ) * orbitTurns - numerator)| := norm_exp_I_sub_one_le _
        _ = 2 * π * |(q : ℝ) * orbitTurns - numerator| := by
          rw [abs_mul, abs_of_pos (show (0 : ℝ) < 2 * π by positivity)]
        _ ≤ _ := mul_le_mul_of_nonneg_left closeApproximation (by positivity)
    have incompatibleBounds := lowerChordEstimate.trans upperChordEstimate
    have separationPowerPositive : 0 < (separation : ℝ) ^ exponent := by positivity
    dsimp [denominatorCap] at incompatibleBounds
    push_cast at incompatibleBounds
    rw [mul_one_div, div_le_div_iff₀ separationPowerPositive (by positivity)] at incompatibleBounds
    have scaledCircleBound : (2 * π) * (separation : ℝ) ^ exponent <
        8 * (separation : ℝ) ^ exponent :=
      mul_lt_mul_of_pos_right (by linarith [Real.pi_lt_d2]) separationPowerPositive
    linarith only [incompatibleBounds, scaledCircleBound]
  have closeEnoughToHitIntervals : |(q : ℝ) * orbitTurns - numerator| < 1 / q := by
    have qLeCapReal : (q : ℝ) ≤ (denominatorCap : ℝ) := by exact_mod_cast qLeCap
    exact closeApproximation.trans_lt (one_div_lt_one_div_of_lt qPositiveReal (by linarith))
  have twiceQWithinSearchBound :
      2 * q ≤ criticalSearchBound start inverseSlope coefficientBound interceptBound inverseGap separation := by
    rw [searchBoundIsTwiceCap]
    omega

  rcases negativeOffsetOrDominantSine with ⟨inverseGapPositive, offsetGap⟩ |
    ⟨offsetZero, sineDominates⟩
  · -- Aim for an interval centered at the target, but start the search at q.
    obtain ⟨m, windowStart, windowEnd, wrap, hitLower, hitUpper⟩ :=
      exists_index_frac_in_interval qPositive coprime closeEnoughToHitIntervals q (targetTurns - 1 / q)
    have smallTurnError : |turnError m wrap| < 1 / q := by
      unfold turnError
      have twiceWidth : (2 : ℝ) / q = 1 / q + 1 / q := by ring
      exact abs_lt.mpr ⟨by linarith, by linarith⟩
    have smallAngle : |angle m wrap| < 2 * π / q := by
      rw [angleMagnitude]
      calc
        _ < 2 * π * (1 / q) := mul_lt_mul_of_pos_left smallTurnError (by positivity)
        _ = _ := by ring
    refine ⟨m, by omega, by omega, ?_⟩
    rw [ratioAsExp m wrap, exp_ofReal_mul_I_re, exp_ofReal_mul_I_im]
    exact trig_form_neg_of_small_angle (q := q) (m := m) slopePositive slopeUpper
      sineCoeffUpper interceptUpper inverseGapPositive offsetGap (by omega) (by omega) smallAngle
  · -- With no offset we need the sine term to have negative sign. Choose the
    -- interval to the right of the target when the coefficient is negative,
    -- and to the left when the coefficient is positive.
    have sineCoeffNonzero : sineCoeff ≠ 0 := by
      intro vanishes
      rw [vanishes, abs_zero] at sineDominates
      linarith only [slopePositive, sineDominates]
    have signedHit : ∃ (m : ℕ) (wrap : ℤ), m < q ∧ sineCoeff * turnError m wrap < 0 ∧
        |turnError m wrap| < 2 / q := by
      have widthPositive : (0 : ℝ) < 2 / q := by positivity
      rcases lt_or_gt_of_ne sineCoeffNonzero with sineCoeffNegative | sineCoeffPositive
      · obtain ⟨m, -, windowEnd, wrap, hitLower, hitUpper⟩ :=
          exists_index_frac_in_interval qPositive coprime closeEnoughToHitIntervals 0 targetTurns
        have turnPositive : 0 < turnError m wrap := by unfold turnError; linarith
        have turnUpper : turnError m wrap < 2 / q := by unfold turnError; linarith
        exact ⟨m, wrap, by omega, mul_neg_of_neg_of_pos sineCoeffNegative turnPositive,
          abs_lt.mpr ⟨by linarith, turnUpper⟩⟩
      · obtain ⟨m, -, windowEnd, wrap, hitLower, hitUpper⟩ :=
          exists_index_frac_in_interval qPositive coprime closeEnoughToHitIntervals 0
            (targetTurns - 2 / q)
        have turnNegative : turnError m wrap < 0 := by unfold turnError; linarith
        have turnLower : -(2 / (q : ℝ)) < turnError m wrap := by unfold turnError; linarith
        exact ⟨m, wrap, by omega, mul_neg_of_pos_of_neg sineCoeffPositive turnNegative,
          abs_lt.mpr ⟨turnLower, by linarith⟩⟩
    obtain ⟨m, wrap, beforeDenominator, signedTurnError, smallTurnError⟩ := signedHit
    let θ := angle m wrap
    have smallAngle : |θ| < 4 * π / q := by
      change |angle m wrap| < _
      rw [angleMagnitude]
      calc
        _ < 2 * π * (2 / q) := mul_lt_mul_of_pos_left smallTurnError (by positivity)
        _ = _ := by ring
    have signedAngle : sineCoeff * θ < 0 := by
      change sineCoeff * (2 * π * turnError m wrap) < 0
      rw [show sineCoeff * (2 * π * turnError m wrap) =
        2 * π * (sineCoeff * turnError m wrap) by ring]
      exact mul_neg_of_pos_of_neg (by positivity) signedTurnError
    have trigNegative := trig_form_neg_of_sign_angle (q := q) inverseSlopePositive
      slopeLower interceptUpper sineDominates (by omega) beforeDenominator signedAngle smallAngle

    -- This search started at zero. Exclude an early hit using separation from
    -- the target. An exact hit is impossible since the angle is nonzero and |θ| < π.
    have afterRequestedStart : start ≤ m := by
      by_contra tooEarly
      have qAtLeastFour : (4 : ℝ) ≤ q := by exact_mod_cast (show 4 ≤ q by omega)
      have angleBelowPi : |θ| < π := smallAngle.trans_le (by
        rw [div_le_iff₀ qPositiveReal, mul_comm (4 : ℝ) π]
        exact mul_le_mul_of_nonneg_left qAtLeastFour Real.pi_pos.le)
      have angleNonzero : θ ≠ 0 := by
        intro angleZero
        rw [angleZero] at signedAngle
        simp at signedAngle
      have sineNonzero : Real.sin θ ≠ 0 := by
        rcases lt_or_gt_of_ne angleNonzero with angleNegative | anglePositive
        · have negativeAngleBelowPi : -θ < π := by rwa [abs_of_neg angleNegative] at angleBelowPi
          have sineOfNegativeAnglePositive :=
            Real.sin_pos_of_pos_of_lt_pi (neg_pos.mpr angleNegative) negativeAngleBelowPi
          rw [Real.sin_neg] at sineOfNegativeAnglePositive
          exact (neg_pos.mp sineOfNegativeAnglePositive).ne
        · have positiveAngleBelowPi : θ < π := by rwa [abs_of_pos anglePositive] at angleBelowPi
          exact (Real.sin_pos_of_pos_of_lt_pi anglePositive positiveAngleBelowPi).ne'
      have notAnExactHit : rotation ^ m ≠ target := by
        intro hit
        apply sineNonzero
        have ratioImaginaryPart := congrArg Complex.im (ratioAsExp m wrap)
        rw [hit, div_self targetNonzero, exp_ofReal_mul_I_im] at ratioImaginaryPart
        simpa using ratioImaginaryPart.symm
      have chordLeAngle : ‖rotation ^ m - target‖ ≤ |θ| := by
        have chordIdentity : rotation ^ m - target = (rotation ^ m / target - 1) * target := by
          field_simp [targetNonzero]
        rw [chordIdentity, norm_mul, targetUnit, mul_one, ratioAsExp m wrap]
        exact norm_exp_I_sub_one_le θ
      have boundFromSeparation : 1 / (separation : ℝ) ^ (m + 1) ≤ 4 * π / q :=
        (targetSeparation m notAnExactHit).trans (chordLeAngle.trans smallAngle.le)
      rw [div_le_div_iff₀ (by positivity : 0 < (separation : ℝ) ^ (m + 1)) qPositiveReal]
        at boundFromSeparation
      have indexPowerLeStartPower : (separation : ℝ) ^ (m + 1) ≤ (separation : ℝ) ^ start :=
        pow_le_pow_right₀ separationAtLeastOneReal (by omega)
      have qLeFourPiTimesStartPower : (q : ℝ) ≤ 4 * π * (separation : ℝ) ^ start :=
        (by linarith only [boundFromSeparation] :
          (q : ℝ) ≤ 4 * π * (separation : ℝ) ^ (m + 1)).trans
            (mul_le_mul_of_nonneg_left indexPowerLeStartPower (by positivity))
      have fourPiTimesStartPowerLtBudget :
          4 * π * (separation : ℝ) ^ start < 16 * (separation : ℝ) ^ start :=
        mul_lt_mul_of_pos_right (by linarith [Real.pi_lt_d2]) (by positivity)
      have budgetLtQ : 16 * (separation : ℝ) ^ start < q := by
        exact_mod_cast (show 16 * separation ^ start < q from earlyPartOfBudget.trans_lt denominatorBeyondBudget)
      linarith only [qLeFourPiTimesStartPower, fourPiTimesStartPowerLtBudget, budgetLtQ]
    refine ⟨m, afterRequestedStart, by omega, ?_⟩
    rw [ratioAsExp m wrap, exp_ofReal_mul_I_re, exp_ofReal_mul_I_im, offsetZero, add_zero]
    exact trigNegative

end SkolemPositivityTeaching
