import Notes.RecurrenceCoefficientTowerTail.Proof
import Notes.RecurrenceCoefficientTowerTail.WedgeAndProximity

/-!
Project 03 · P.M15024:260–360.
The shared numerical boundary is the preceding K30 estimate at allowance
340. At the same chosen kernel, the new K39 estimate supplies the older
reading proof of the K40 and recurrence estimates. This file connects
those proof stages; it does not supply arithmetic validity.
-/

namespace FixedProximityTowerTeaching

open ArithmeticCore.Roth2.Subspace2 RecurrenceCoefficientTowerTeaching

/-- The K39 function at a specified K30 kernel, keeping the five exact
geometry constants and the specialization built into `importedKappa39`. -/
def proximityCoefficient (kernel : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) : ℕ → ℕ → ℕ → ℕ :=
  importedKappa39 kernel secondMinkowskiConstant (reducedBasisConstant integralApproximationDegreeFactor)
    (wedgeRigidityConstant secondMinkowskiConstant) integralPointScalingConstant

/-- The new wedge/proximity proof supplies precisely the earlier input
expected by the recurrence coefficient's K40 stage. -/
theorem proximityEnvelopeOfKappa30 {kernel : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ}
    (prior : Kappa30Envelope kernel) : Kappa39Envelope (proximityCoefficient kernel) :=
  fun {y n d t} room orderLe degreeLe exponentBound =>
    proximityCoefficientBelowTower prior room orderLe degreeLe exponentBound

/-- The explicit recurrence coefficient bound from the original numerical
K30 frontier, with no validity theorem used or asserted. -/
theorem recurrenceCoefficientLeTowerOfKappa30 {kernel : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ}
    (prior : Kappa30Envelope kernel) (n e d : ℕ) :
    exponentialZeroBoundConstant (kappa40_2 (proximityCoefficient kernel)) heightGapDenominator n e d ≤
      2 ^ 2 ^ StatementData.expTower 4 (n + e + d + 440) :=
  recurrenceCoefficientLeExplicitTower (proximityEnvelopeOfKappa30 prior) n e d

end FixedProximityTowerTeaching
