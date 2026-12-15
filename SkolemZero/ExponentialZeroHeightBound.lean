import P.Roth.E.ExponentialZeroHeightBoundParameters

/-!
# From a vanishing power sum to an exponent bound

The vanishing-sum estimate selects a ratio of two distinct bases and
bounds its height times the absolute exponent. Nondegeneracy makes that
ratio non-torsion, so the lower height bound converts the ratio estimate
into a bound for the exponent itself.

Evaluating the polynomial coefficients introduces a term proportional
to the logarithm of one plus the absolute exponent. We first keep this
term separate from the input height and log discriminant. The supplied
real inequality then removes it, once, at the end of the argument.

Source: [project-03 P.M18667, lines 10–90](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-03/src/P/M18667.lean#L10-L90).
This is the conditional ExponentialPolynomialZeroBounds bridge. It does
not prove the six input estimates, compute their specialized constants,
or prove the separate bound on the discriminant of a generated field.
-/

noncomputable section

namespace SkolemZeroTeaching

open ArithmeticCore.Roth2.Subspace2
open NumberField

-- Project 03 · P.M18667 · lines 27–47, factored
private theorem summedEvaluationHeights {K : Type} [Field K] [NumberField K]
    (evaluationHeight : IntegerEvalHeightBound) (coordinateHeight : CoordinateFormHeightBound)
    {termCount polynomialDegree : ℕ} (bases : Fin termCount → K) (polynomials : Fin termCount → Polynomial K)
    (degreeBound : ∀ i, (polynomials i).natDegree ≤ polynomialDegree)
    (nonnegativeBaseHeight : 0 ≤ formHeight2 bases) (index : ℤ) :
    (∑ i, (formHeight2 ![(polynomials i).eval (index : K)] + formHeight2 ![bases i])) ≤
      exponentialPolynomialHeight polynomialDegree bases polynomials + termCount * formHeight2 bases +
        termCount * polynomialDegree * Real.log (|(index : ℝ)| + 1) + termCount * polynomialDegree := by
  let logIndex := Real.log (|(index : ℝ)| + 1)
  have degreeLogBound : Real.log ((polynomialDegree : ℝ) + 1) ≤ polynomialDegree := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < (polynomialDegree : ℝ) + 1 by positivity)
    linarith
  have oneTerm (i : Fin termCount) :
      formHeight2 ![(polynomials i).eval (index : K)] + formHeight2 ![bases i] ≤
        formHeight2 (fun j : Fin (polynomialDegree + 1) => (polynomials i).coeff j) +
          formHeight2 bases + polynomialDegree * logIndex + polynomialDegree := by
    have polynomialTerm := evaluationHeight K polynomialDegree (polynomials i) (degreeBound i) index
    have baseTerm := coordinateHeight K termCount bases i
    linarith
  calc
    (∑ i, (formHeight2 ![(polynomials i).eval (index : K)] + formHeight2 ![bases i])) ≤
        ∑ i : Fin termCount, (formHeight2 (fun j : Fin (polynomialDegree + 1) => (polynomials i).coeff j) +
          formHeight2 bases + polynomialDegree * logIndex + polynomialDegree) :=
      Finset.sum_le_sum fun i _ => oneTerm i
    _ = (∑ i : Fin termCount, formHeight2 (fun j : Fin (polynomialDegree + 1) => (polynomials i).coeff j)) +
          termCount * (formHeight2 bases + polynomialDegree * logIndex + polynomialDegree) := by
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring
    _ ≤ _ := by
      have totalHeightDef : exponentialPolynomialHeight polynomialDegree bases polynomials =
          formHeight2 bases + ∑ i, formHeight2 (fun j : Fin (polynomialDegree + 1) => (polynomials i).coeff j) := rfl
      rw [totalHeightDef]
      change _ ≤ _ + termCount * formHeight2 bases + termCount * polynomialDegree * logIndex +
        termCount * polynomialDegree
      nlinarith

-- Project 03 · P.M18667 · lines 82–90, factored
private theorem absorbLogarithmicCorrection (logarithmicBound : LogarithmicInequalityBound)
    {magnitude budget mainCoefficient logCoefficient : ℝ}
    (magnitudeNonnegative : 0 ≤ magnitude) (logCoefficientNonnegative : 0 ≤ logCoefficient)
    (budgetAtLeastOne : 1 ≤ budget)
    (boundWithLog : magnitude ≤ mainCoefficient * budget + logCoefficient * Real.log (magnitude + 1)) :
    magnitude ≤ (2 * mainCoefficient + logCoefficient ^ 2) * budget := by
  calc
    magnitude ≤ 2 * (mainCoefficient * budget) + logCoefficient ^ 2 :=
      logarithmicBound magnitude (mainCoefficient * budget) logCoefficient
        magnitudeNonnegative logCoefficientNonnegative boundWithLog
    _ ≤ 2 * (mainCoefficient * budget) + logCoefficient ^ 2 * budget :=
      add_le_add le_rfl (le_mul_of_one_le_right (sq_nonneg logCoefficient) budgetAtLeastOne)
    _ = (2 * mainCoefficient + logCoefficient ^ 2) * budget := by ring

-- Project 03 · P.M18667 · lines 10–90
/-- Derive the exponential-polynomial zero bound from the six supplied height estimates. -/
theorem exponentialZerosBoundedByPowerSumHeights {sumBound : ℕ → ℕ → ℕ → ℕ} {gapDenominator : ℕ → ℕ}
    (vanishingSum : VanishingSumRatioHeightBound sumBound)
    (nonTorsionHeight : NonTorsionHeightLowerBound gapDenominator)
    (evaluationHeight : IntegerEvalHeightBound) (coordinateHeight : CoordinateFormHeightBound)
    (logarithmicBound : LogarithmicInequalityBound) (heightLowerBounds : FormHeightAndSupNormLowerBounds) :
    ExponentialPolynomialZeroBounds (exponentialZeroBoundConstant sumBound gapDenominator) := by
  intro termCount polynomialDegree fieldDegree K _ _ degreeOfField bases polynomials
    nondegenerate degreeBound index sumZero someEvaluationNonzero
  obtain ⟨basesNonzero, noTorsionRatios⟩ := nondegenerate
  have evaluationsNonzero : (fun i => (polynomials i).eval (index : K)) ≠ 0 := by
    obtain ⟨i, nonzero⟩ := someEvaluationNonzero
    intro allZero
    exact nonzero (congrFun allZero i)
  obtain ⟨i, j, distinct, _, _, ratioEstimate⟩ :=
    vanishingSum K fieldDegree degreeOfField termCount (fun l => (polynomials l).eval (index : K))
      bases index basesNonzero evaluationsNonzero sumZero
  let magnitude : ℝ := |(index : ℝ)|
  let gapFactor : ℝ := gapDenominator fieldDegree
  have magnitudeNonnegative : 0 ≤ magnitude := abs_nonneg _
  have gapFactorNonnegative : 0 ≤ gapFactor := Nat.cast_nonneg _
  -- The ratio estimate is useful because non-torsion gives a positive height gap.
  have ratioNonzero : bases i / bases j ≠ 0 := div_ne_zero (basesNonzero i) (basesNonzero j)
  have ratioHeightGap : 1 ≤ gapFactor * formHeight2 ![bases i / bases j] :=
    nonTorsionHeight K fieldDegree degreeOfField (bases i / bases j) ratioNonzero
      (noTorsionRatios i j distinct)
  have magnitudeLeScaledRatioHeight :
      magnitude ≤ gapFactor * (magnitude * formHeight2 ![bases i / bases j]) := by
    calc
      magnitude = magnitude * 1 := by rw [mul_one]
      _ ≤ magnitude * (gapFactor * formHeight2 ![bases i / bases j]) :=
        mul_le_mul_of_nonneg_left ratioHeightGap magnitudeNonnegative
      _ = gapFactor * (magnitude * formHeight2 ![bases i / bases j]) := by ring
  -- Keep the intrinsic height budget separate from the logarithm of the unknown index.
  let heightBudget : ℝ := 1 + exponentialPolynomialHeight polynomialDegree bases polynomials + Real.log |(discr K : ℝ)|
  let logIndex : ℝ := Real.log (magnitude + 1)
  obtain ⟨baseHeightNonnegative, heightIncludingDiscriminant⟩ := heightLowerBounds.1 K termCount bases
  have discrLogNonnegative : 0 ≤ Real.log |(discr K : ℝ)| := by
    change 1 + formHeight2 bases ≤ 1 + formHeight2 bases + Real.log |(discr K : ℝ)| at heightIncludingDiscriminant
    linarith
  have coefficientHeightNonnegative (i : Fin termCount) :
      0 ≤ formHeight2 (fun j : Fin (polynomialDegree + 1) => (polynomials i).coeff j) :=
    (heightLowerBounds.1 K _ _).1
  have totalHeightDef : exponentialPolynomialHeight polynomialDegree bases polynomials =
      formHeight2 bases + ∑ i, formHeight2 (fun j : Fin (polynomialDegree + 1) => (polynomials i).coeff j) := rfl
  have coefficientHeightSumNonnegative :
      0 ≤ ∑ i, formHeight2 (fun j : Fin (polynomialDegree + 1) => (polynomials i).coeff j) :=
    Finset.sum_nonneg fun i _ => coefficientHeightNonnegative i
  have totalHeightNonnegative : 0 ≤ exponentialPolynomialHeight polynomialDegree bases polynomials := by
    rw [totalHeightDef]
    exact add_nonneg baseHeightNonnegative coefficientHeightSumNonnegative
  have budgetAtLeastOne : 1 ≤ heightBudget := by linarith
  have baseHeightLeBudget : formHeight2 bases ≤ heightBudget := by
    dsimp only [heightBudget]
    rw [totalHeightDef]
    linarith
  have discrLeBudget : 1 + Real.log |(discr K : ℝ)| ≤ heightBudget := by linarith
  have totalHeightLeBudget : exponentialPolynomialHeight polynomialDegree bases polynomials ≤ heightBudget := by linarith
  have indexedHeightSum := summedEvaluationHeights evaluationHeight coordinateHeight bases polynomials
    degreeBound baseHeightNonnegative index
  have onlyInputBudget :
      exponentialPolynomialHeight polynomialDegree bases polynomials + termCount * formHeight2 bases +
        termCount * polynomialDegree ≤ (termCount + 1 + termCount * polynomialDegree : ℝ) * heightBudget := by
    have scaledBaseHeight := mul_le_mul_of_nonneg_left baseHeightLeBudget (Nat.cast_nonneg termCount : (0 : ℝ) ≤ termCount)
    have scaledDegree : (termCount : ℝ) * polynomialDegree ≤ termCount * polynomialDegree * heightBudget :=
      le_mul_of_one_le_right (by positivity) budgetAtLeastOne
    nlinarith
  have evaluatedHeightBudget :
      (∑ l, (formHeight2 ![(polynomials l).eval (index : K)] + formHeight2 ![bases l])) ≤
        (termCount + 1 + termCount * polynomialDegree : ℝ) * heightBudget + termCount * polynomialDegree * logIndex := by
    refine indexedHeightSum.trans ?_
    change exponentialPolynomialHeight polynomialDegree bases polynomials + termCount * formHeight2 bases +
      termCount * polynomialDegree * logIndex + termCount * polynomialDegree ≤ _
    linarith
  let heightFactor : ℝ := 2 * ((termCount : ℝ) ^ 2 + 2)
  let sumConstant : ℝ := maxConstantUpTo sumBound termCount fieldDegree
  let budgetCoefficient : ℝ := heightFactor * (termCount + 1 + termCount * polynomialDegree) + sumConstant
  let logCoefficient : ℝ := heightFactor * termCount * polynomialDegree
  have ratioHeightBudget :
      magnitude * formHeight2 ![bases i / bases j] ≤ budgetCoefficient * heightBudget + logCoefficient * logIndex := by
    refine ratioEstimate.trans ?_
    calc
      heightFactor * (∑ l, (formHeight2 ![(polynomials l).eval (index : K)] + formHeight2 ![bases l])) +
          sumConstant * (1 + Real.log |(discr K : ℝ)|) ≤
          heightFactor * ((termCount + 1 + termCount * polynomialDegree) * heightBudget +
            termCount * polynomialDegree * logIndex) + sumConstant * heightBudget :=
        add_le_add (mul_le_mul_of_nonneg_left evaluatedHeightBudget (by positivity))
          (mul_le_mul_of_nonneg_left discrLeBudget (Nat.cast_nonneg _))
      _ = budgetCoefficient * heightBudget + logCoefficient * logIndex := by
        dsimp only [budgetCoefficient, logCoefficient]
        ring
  have magnitudeBudgetWithLog : magnitude ≤
      (gapFactor * budgetCoefficient) * heightBudget + (gapFactor * logCoefficient) * Real.log (magnitude + 1) := by
    calc
      magnitude ≤ gapFactor * (magnitude * formHeight2 ![bases i / bases j]) := magnitudeLeScaledRatioHeight
      _ ≤ gapFactor * (budgetCoefficient * heightBudget + logCoefficient * logIndex) :=
        mul_le_mul_of_nonneg_left ratioHeightBudget gapFactorNonnegative
      _ = _ := by change _ = _ + (gapFactor * logCoefficient) * logIndex; ring
  have magnitudeBudget := absorbLogarithmicCorrection logarithmicBound magnitudeNonnegative
    (show 0 ≤ gapFactor * logCoefficient by positivity) budgetAtLeastOne magnitudeBudgetWithLog
  have coefficientMatches : (exponentialZeroBoundConstant sumBound gapDenominator termCount polynomialDegree fieldDegree : ℝ) =
      2 * (gapFactor * budgetCoefficient) + (gapFactor * logCoefficient) ^ 2 := by
    change ((2 * gapDenominator fieldDegree *
        (2 * (termCount ^ 2 + 2) * (termCount + 1 + termCount * polynomialDegree) +
          maxConstantUpTo sumBound termCount fieldDegree) +
        (gapDenominator fieldDegree * (2 * (termCount ^ 2 + 2) * termCount * polynomialDegree)) ^ 2 : ℕ) : ℝ) = _
    dsimp only [gapFactor, budgetCoefficient, logCoefficient, heightFactor, sumConstant]
    push_cast
    ring
  change magnitude ≤ (exponentialZeroBoundConstant sumBound gapDenominator termCount polynomialDegree fieldDegree : ℝ) *
    heightBudget
  rw [coefficientMatches]
  exact magnitudeBudget

end SkolemZeroTeaching
