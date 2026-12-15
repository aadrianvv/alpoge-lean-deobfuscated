import RationalAbc.LocalEstimate.CharacterLift

/-!
# An operator lift for every representation satisfying the cutoff

Project 11, P.M23357. Reading of Alpöge–Anonymous–Claude.
The sequence c is fixed before the field, the algebra and the operator
family. Its integer character polynomial is the same for every lift.
The companion construction of the duality map is a separate argument.
-/

noncomputable section

namespace RationalAbcReading.LocalGeometry

namespace LinearSystems.Coordinates.WittCoordinates
open MvPolynomial

variable {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ}

theorem exists_operatorLift {c : ℕ → ℕ} (hc : CharacterCoefficients p c) {K : Type} [Field K] [CharP K p] [Infinite K] {E : Type} [Ring E]
    [Algebra K E] (D : ℕ) {t : WittMultiIndex (coordinateDepth dep) →₀ E} (ht : OperatorRepresentation p K t)
    (hCutoff : ∀ I (β : Coordinate dep), p ^ (D + β.1.2 + 1) ≤ slotDegree p I β → t I = 0) :
    ∃ ϱ ν, OperatorLift p K D t (integerCharacterPolynomial p dep c K) ϱ ν := by
  obtain ⟨A, _, _, f, T, hf, hT, hcoeff, hEvaluate⟩ := ht.exists_multiplicative_polynomial
  obtain ⟨n, M, h, hM, hPoint⟩ := WeightSums.exists_nilpotentParameters hc ht hCutoff hf hT hcoeff hEvaluate
  obtain ⟨M', ν, g⟩ := h.exists_reversedFactors hc
  exact ⟨_, _, WeightSums.lift_of_reversedFactors hc h g hM hPoint⟩

end LinearSystems.Coordinates.WittCoordinates

end RationalAbcReading.LocalGeometry
