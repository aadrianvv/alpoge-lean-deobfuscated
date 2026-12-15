import SkolemZero.ExponentialZeroHeightBound
import SkolemZero.IntegerPolynomialEvaluationHeight
import SkolemZero.CoordinateFormHeight
import SkolemZero.AbsorbLogarithmicSelfBound

/-!
# An exponent bound with three explicit height inputs

The six-input proof in `ExponentialZeroHeightBound` uses integer evaluation
for the coefficients, coordinate height for the bases, and logarithmic
absorption for the final error. The companion proofs supply those three
inputs; vanishing-sum ratios, the nontorsion gap, and basic height
lower bounds remain hypotheses.
-/

namespace SkolemZeroTeaching
open ArithmeticCore.Roth2.Subspace2

-- Project 03 · P.M18667 · lines 10–90 · w781877 · adapted
-- Supply the P.M97467, P.M98213 and P.M31919 premises as in P.M48687:128.
/-- Supply evaluation height, coordinate height and logarithmic absorption
to the readable exponent deduction, leaving its other three inputs explicit. -/
theorem exponentialZerosBoundedWithThreeHeightInputs
    {sumBound : ℕ → ℕ → ℕ → ℕ} {gapDenominator : ℕ → ℕ}
    (vanishingSum : VanishingSumRatioHeightBound sumBound)
    (nonTorsionHeight : NonTorsionHeightLowerBound gapDenominator)
    (heightLowerBounds : FormHeightAndSupNormLowerBounds) :
    ExponentialPolynomialZeroBounds (exponentialZeroBoundConstant sumBound gapDenominator) :=
  exponentialZerosBoundedByPowerSumHeights vanishingSum nonTorsionHeight
    integerPolynomialEvaluationHeight coordinateFormHeightLe
    absorbLogarithmicSelfBound heightLowerBounds

end SkolemZeroTeaching
