import SkolemZero.ExponentialZeroHeightBound
import SkolemZero.IntegerPolynomialEvaluationHeight
import SkolemZero.AbsorbLogarithmicSelfBound

/-!
# An exponent bound with four explicit height inputs

The six-input proof in `ExponentialZeroHeightBound` uses integer evaluation
in the coefficient estimate and removes a logarithmic error at the end.
The two companion proofs now supply those inputs. The vanishing-sum,
nontorsion, coordinate-height and basic height estimates remain hypotheses.
-/

namespace SkolemZeroTeaching
open ArithmeticCore.Roth2.Subspace2

-- Project 03 · P.M18667 · lines 10–90 · w781877 · specialized at the P.M97467 and P.M31919 premises
/-- Supply integer-evaluation height and logarithmic absorption to the readable
exponent deduction. This leaves the other four height inputs explicit. -/
theorem exponentialZerosBoundedWithFourHeightInputs
    {sumBound : ℕ → ℕ → ℕ → ℕ} {gapDenominator : ℕ → ℕ}
    (vanishingSum : VanishingSumRatioHeightBound sumBound)
    (nonTorsionHeight : NonTorsionHeightLowerBound gapDenominator)
    (coordinateHeight : CoordinateFormHeightBound)
    (heightLowerBounds : FormHeightAndSupNormLowerBounds) :
    ExponentialPolynomialZeroBounds (exponentialZeroBoundConstant sumBound gapDenominator) :=
  exponentialZerosBoundedByPowerSumHeights vanishingSum nonTorsionHeight
    integerPolynomialEvaluationHeight coordinateHeight absorbLogarithmicSelfBound heightLowerBounds

end SkolemZeroTeaching
