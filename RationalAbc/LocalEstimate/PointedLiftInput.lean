import RationalAbc.LocalEstimate.GridActionModel

/-!
# One duality datum for every approximate action

P.M57609, lines 24–26 of project 11, reading of Alpöge–Anonymous–Claude.
The pair (π, e) is chosen after the prime and slot depths. It must work
uniformly over all spaces, strips, precisions D and tolerance parameters η
satisfying the size conditions.
-/

noncomputable section

namespace RationalAbcReading.LocalGeometry

open LinearSystems.Coordinates.GaussianGrid LinearSystems.Coordinates.WittCoordinates

open LinearSystems.Coordinates (LatticeExpression)

-- Project 11 · P.M57609 · lines 3–8, 24–26, 130
section
open Filter MeasureTheory
open scoped NNReal BigOperators
namespace PrimeGeometry.Estimates
open LinearSystems LinearSystems.ValuedSpace LinearSystems.SubmoduleModel
open LinearSystems.Coordinates (LatticeExpression)
def PointedLiftInput : Prop := ∀ (p : ℕ) [Fact p.Prime] (ι : Type) [Fintype ι] [DecidableEq ι] (dep : ι → ℕ),
  ∃ π e, WittDualityData p dep (PrimeFieldClosure p) π e ∧ ∀ (Ω : ValuedSpace.{0} (PrimeFieldClosure p)) (κ : ℝ) (X : GaussianModel p Ω (slotLevel dep) κ) (P : BoxParameters) (D : ℕ) (η : ℝ),
    0 ≤ P.R + P.Δ → Fintype.card (Coordinate dep) * (P.R + P.Δ + 2) < p → ApproximateAction X P D η → Nonempty (PointedWittLift X P η e)
end PrimeGeometry.Estimates
end

end RationalAbcReading.LocalGeometry
