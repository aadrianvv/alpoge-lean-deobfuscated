import SkolemZero.ExponentialZeroBoundWithThreeInputs
import Notes.NontorsionHeightGap.Proof
import Notes.ExponentialZeroArithmetic.BasicHeightBounds

/-!
# An exponent bound from the vanishing-sum ratio estimate

The five other height estimates are supplied by their readable proofs.
The nontorsion and basic inequalities close two remaining inputs of the
three-input exponent proof. The vanishing-sum ratio estimate stays explicit.
-/

namespace SkolemZeroTeaching
open ArithmeticCore.Roth2.Subspace2

-- Project 03 · P.M18667 · lines 10–90 · w781877 · adapted
-- Fill the last five arguments from the same five premises as P.M48687:126–128.
/-- Leave only the vanishing-sum ratio height estimate as a hypothesis. -/
theorem exponentialZerosBoundedFromVanishingSumRatios
    {sumBound : ℕ → ℕ → ℕ → ℕ}
    (vanishingRatios : VanishingSumRatioHeightBound sumBound) :
    ExponentialPolynomialZeroBounds
      (exponentialZeroBoundConstant sumBound NontorsionHeightGapTeaching.nonTorsionHeightGapDenominator) :=
  exponentialZerosBoundedWithThreeHeightInputs vanishingRatios
    NontorsionHeightGapTeaching.heightGapOfNotRootOfUnity ExponentialZeroArithmeticTeaching.basicHeightBounds

end SkolemZeroTeaching
