import RationalAbc.LocalEstimate.WittDuality
import RationalAbc.LocalEstimate.OperatorLiftExistence

/-!
# The same integer polynomial supplies duality and every operator lift

Project 11, P.M91836. Reading of Alpöge–Anonymous–Claude.
Choose the character coefficients once and use them on both sides.
The polynomial family is fixed before the target algebra E, shift D and
representation t are introduced. Each representation satisfying the
displayed slot cutoff then has its own evaluation map and generators.
-/

noncomputable section

namespace RationalAbcReading.LocalGeometry

namespace LinearSystems.Coordinates.WittCoordinates
open MvPolynomial

theorem exists_witt_lifting (p : ℕ) [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (K : Type) [Field K]
    [CharP K p] [Infinite K] : ∃ π e, WittDualityData p dep K π e ∧ ∀ (E : Type) [Ring E] [Algebra K E] (D : ℕ)
      (t : WittMultiIndex (coordinateDepth dep) →₀ E), OperatorRepresentation p K t → (∀ I (β : Coordinate dep), p ^ (D + β.1.2 + 1) ≤ slotDegree p I β → t I = 0) →
      ∃ ϱ ν, OperatorLift p K D t e ϱ ν := by
  obtain ⟨c, hc⟩ := exists_characterCoefficients (p := p)
  obtain ⟨π, hπ⟩ := exists_dualityData (dep := dep) hc K
  exact ⟨π, _, hπ, fun E _ _ D t ht hCutoff => exists_operatorLift hc D ht hCutoff⟩

end LinearSystems.Coordinates.WittCoordinates

end RationalAbcReading.LocalGeometry
