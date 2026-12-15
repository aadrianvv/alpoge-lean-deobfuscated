import RationalAbc.LocalEstimate.RelativeModel

/-!
# Comparing grid weights with weights of monomials

Readings from project 11, Alpöge–Anonymous–Claude.
P.M59360 expands the additive weight on a finitely supported index
and evaluates it at a singleton. P.M57609:110 identifies the inputs
used for the vanishing of low-weight coefficient projections.
-/

noncomputable section

namespace RationalAbcReading.LocalGeometry

open LinearSystems.Coordinates.GaussianGrid LinearSystems.Coordinates.WittCoordinates

open LinearSystems.Coordinates (LatticeExpression)

-- Project 11 · P.M59360 · lines 7–10, 16–22, 27–30
section
namespace LinearSystems.Coordinates.WittCoordinates.WeightSums

variable {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ}
omit [Fact p.Prime] [DecidableEq ι] in
theorem real_weight_eq_sum (w : Coordinate dep → ℝ) (s : WittMultiIndex dep) : Finsupp.weight w s = ∑ β, s β * w β := by
  rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp)]
  simp

omit [Fact p.Prime] [Fintype ι] [DecidableEq ι] in
theorem dualWeight_add (ω : ι → ℝ) (s s' : WittMultiIndex dep) : dualIndexWeight p ω (s + s') = dualIndexWeight p ω s + dualIndexWeight p ω s' := map_add _ _ _
omit [Fact p.Prime] [Fintype ι] [DecidableEq ι] in
theorem dualWeight_single (ω : ι → ℝ) (β : Coordinate dep) (e : ℕ) :
    dualIndexWeight p ω (Finsupp.single β e) = e * (ω β.1.1 / (p : ℝ) ^ β.1.2) := by
  simp [dualIndexWeight, Finsupp.weight_single]
end LinearSystems.Coordinates.WittCoordinates.WeightSums
end

-- Project 11 · P.M57609 · lines 3–8, 110, 130
section
open Filter MeasureTheory
open scoped NNReal BigOperators
namespace PrimeGeometry.Estimates
open LinearSystems LinearSystems.ValuedSpace LinearSystems.SubmoduleModel
open LinearSystems.Coordinates (LatticeExpression)
def LowWeightInput : Prop := ScaleInequalities → LiftWeights → LowWeightVanishing
end PrimeGeometry.Estimates
end

end RationalAbcReading.LocalGeometry
