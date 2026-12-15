import RationalAbc.LocalEstimate.GridActionModel

/-!
# Two lifts of the Gaussian grid

P.M31764 first describes a finite graded approximation to an action.
For a source cell h, the target label d in ForwardGridLift satisfies

    h β * p ^ j β ≤ d β ≤ h β * p ^ j β + s

for every coordinate β. The movement bound instead uses c, the defect
parameter of the source grid. Length grows by a factor between 1 and
1 + η. The distinct FiniteGridLift of P.M31216 uses a two-sided
tolerance and also asks for preservation of stable subspaces.

StripGridLift starts directly from the Gaussian model. It measures
length between the outer cell M and liftBase, which discards the part
outside the truncated strip. Its length error is additive, and the
scaled labels approximate the reflected coordinates y within two.
The boundary space in retainedLength below uses a different cutoff.
Neither lift record supplies an existence theorem.
-/

noncomputable section
namespace RationalAbcReading.LocalGeometry

-- Project 11 · P.M31764 · lines 8–12, 65–66, 85, 89–90, 96, 101, 133–146, 149–167
open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
namespace LinearSystems.Coordinates.GaussianGrid
open ValuedSpace SubmoduleModel
section Geometry
variable {B : Type} [Fintype B] [DecidableEq B] (p : ℕ) [Fact p.Prime]
variable {p} {j : B → ℕ}
namespace GaussianModel
variable {Ω : ValuedSpace.{0} (PrimeFieldClosure p)} {κ : ℝ} (X : GaussianModel p Ω j κ)
def retainedLength (P : BoxParameters) : ℝ := ValuedLattice.rel (X.M P) (X.boundarySpace P)
end GaussianModel
structure ForwardGridLift {M : ValuedSpace.{0} (PrimeFieldClosure p)} {c : ℕ} (w : CellGrid M j c) (s : ℕ) (η : ℝ) where
  N : ValuedSpace.{0} (PrimeFieldClosure p)
  a : GradedAction N j
  lift : M.Sub Unit → N.Sub Unit
  lift_inf : ∀ S S', lift (S ⊓ S') = lift S ⊓ lift S'
  lift_top : lift ⊤ = ⊤
  length_lower : ∀ S, subspaceLength S ≤ subspaceLength (lift S)
  length_upper : ∀ S, subspaceLength (lift S) ≤ (1 + η) * subspaceLength S
  le_lift : ∀ d, a.G.gridSpace {d} ≤ lift (w.G.gridSpace {h | ∀ β, h β * p ^ j β ≤ d β ∧ d β ≤ h β * p ^ j β + s})
  lift_le : ∀ H : Set (B → ℕ),
    lift (w.G.gridSpace H) ≤ a.G.gridSpace {d | ∃ h ∈ H, ∀ β, h β * p ^ j β ≤ d β ∧ d β ≤ h β * p ^ j β + s}
  move : ∀ ε d, (a.G.gridSpace {d}).mapEnd (evaluateAction a.T ε) ≤
    lift ((w.G.gridSpace {h | ∀ β, h β * p ^ j β ≤ d β + c * p ^ j β}).mapEnd (w.U ε).1)

structure StripGridLift {Ω : ValuedSpace.{0} (PrimeFieldClosure p)} {κ : ℝ} (X : GaussianModel p Ω j κ) (P : BoxParameters) (D : ℕ) where
  N : ValuedSpace.{0} (PrimeFieldClosure p)
  a : GradedAction N j
  lift : Ω.Sub Unit → N.Sub Unit
  mono : Monotone lift
  lift_inf : ∀ S S', X.liftBase P ≤ S' → lift (S ⊓ S') = lift S ⊓ lift S'
  lift_restrict : ∀ S, lift (S ⊓ X.M P ⊔ X.liftBase P) = lift S
  lift_top : lift ⊤ = ⊤
  length_lower : ∀ S, subspaceLength (S ⊓ X.M P) - subspaceLength (S ⊓ X.liftBase P) ≤ subspaceLength (lift S)
  length_upper : ∀ S, subspaceLength (lift S) ≤ subspaceLength (S ⊓ X.M P) - subspaceLength (S ⊓ X.liftBase P) + P.ε ^ 2 * (P.r * P.Δ ^ Fintype.card B)
  top : ∀ d, a.G.π d ≠ 0 → ∀ β, scaledCoordinate p j D d β ≤ P.R + P.Δ + 2
  le_lift : ∀ d, a.G.gridSpace {d} ≤ lift (X.C.cell (P.truncatedStrip ∩ {ω | ∀ β, |P.y ω β - scaledCoordinate p j D d β| ≤ 2}))
  lift_le : ∀ E, MeasurableSet E →
    lift (X.C.cell E) ≤ a.G.gridSpace {d | ∃ ω ∈ E ∩ P.truncatedStrip, ∀ β, |P.y ω β - scaledCoordinate p j D d β| ≤ 2}
  move : ∀ (z : B → ℤ) (T : Finset B) d (c : ℝ), c ≤ ∑ β ∈ T, (P.A + P.Δ - 3 - scaledCoordinate p j D d β) →
    (a.G.gridSpace {d}).mapEnd (evaluateAction a.T (WittCoordinates.integerWittPoint p (PrimeFieldClosure p) z)) ≤ lift (X.Y z (nonnegativeIndicator T) 0 c)
end Geometry

end LinearSystems.Coordinates.GaussianGrid

end RationalAbcReading.LocalGeometry
end
