import RationalAbc.LocalEstimate.TracePolynomials

/-!
# What an approximate grid action must control

Project 11, readings of Alpöge–Anonymous–Claude. The approximation U
and its inverse are polynomial on blocks between sets defined by floors.
Their coefficients can be nonzero only in the prescribed degrees. The
defect compares U at a sum with the product of its two factors.

UniformLiftInput chooses one discrete tolerance s before the space and
the grid are specified. ApproximateLiftInput asks for lifts of all
sufficiently fine approximations in a fixed model and strip.
-/

noncomputable section

namespace RationalAbcReading.LocalGeometry

open LinearSystems.Coordinates.GaussianGrid LinearSystems.Coordinates.WittCoordinates

open LinearSystems.Coordinates (LatticeExpression)

-- Project 11 · P.M31764 · lines 8–12, 65–66, 85, 89–90, 92, 97–131, 147, 165–167
section
open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
namespace LinearSystems.Coordinates.GaussianGrid
open ValuedSpace SubmoduleModel
section Geometry
variable {B : Type} [Fintype B] [DecidableEq B] (p : ℕ) [Fact p.Prime]
variable {p} {j : B → ℕ}
namespace GaussianModel
variable {Ω : ValuedSpace.{0} (PrimeFieldClosure p)} {κ : ℝ} (X : GaussianModel p Ω j κ)
def floorCell (D : ℕ) (k : B → ℤ) : Set (PairSample B) := {ω | ∀ β, ⌊(ω β).1 * (p : ℝ) ^ D⌋ = k β}
def BlockPolynomial (D : ℕ) (F : WittCoordinates.CoordinateFamily p B (PrimeFieldClosure p) → Ω.toSubmoduleModel.endomorphismAlgebra) : Prop :=
  ∀ k k' : B → ℤ, ∃ co : WittCoordinates.WittMultiIndex (slotDepth j) →₀ Ω.toSubmoduleModel.endomorphismAlgebra,
    (∀ I ∈ co.support, ∀ β, (WittCoordinates.slotDegree p I β : ℤ) = (k β - k' β) * p ^ j β) ∧
    ∀ ξ, X.e (floorCell (p := p) D k') * F ξ * X.e (floorCell (p := p) D k) = evaluateAction co ξ
end GaussianModel

structure Approximation {Ω : ValuedSpace.{0} (PrimeFieldClosure p)} {κ : ℝ} (X : GaussianModel p Ω j κ) (D c : ℕ) where
  U : WittCoordinates.CoordinateFamily p B (PrimeFieldClosure p) → Ω.toSubmoduleModel.endomorphismAlgebraˣ
  zero : U 0 = 1
  poly : X.BlockPolynomial D fun ξ => (U ξ).1
  inverse_poly : X.BlockPolynomial D fun ξ => (U ξ)⁻¹.1
  commutes_sum : ∀ ξ (F : Set (B → ℝ)), MeasurableSet F → Commute (U ξ).1 (X.e (pairSum ⁻¹' F))
  preserves_vertical_cut : ∀ ξ β (a : ℝ), (X.C.cell {ω | a ≤ (ω β).2}).mapEnd (U ξ).1 = X.C.cell {ω | a ≤ (ω β).2}
  defect_bound : ∀ ξ ε β (a : ℝ), (X.C.cell {ω | a ≤ (ω β).1}).mapEnd ((U ε)⁻¹ * (U ξ)⁻¹ * U (ξ + ε)).1 ≤
    X.C.cell {ω | a - c / (p : ℝ) ^ D ≤ (ω β).1}
  pt : ∀ (z : B → ℤ) (T : Finset B) (a : ℝ), (X.Y 0 (nonnegativeIndicator T) 0 a).mapEnd (U (WittCoordinates.integerWittPoint p (PrimeFieldClosure p) z)).1 ≤
    X.Y z (nonnegativeIndicator T) 0 (a - c / (p : ℝ) ^ D)

structure CellGrid (M : ValuedSpace.{0} (PrimeFieldClosure p)) (j : B → ℕ) (c : ℕ) where
  G : GridProjections M (B → ℕ)
  U : WittCoordinates.CoordinateFamily p B (PrimeFieldClosure p) → M.toSubmoduleModel.endomorphismAlgebraˣ
  zero : U 0 = 1
  co : WittCoordinates.WittMultiIndex (slotDepth j) →₀ M.toSubmoduleModel.endomorphismAlgebra
  invCoeffs : WittCoordinates.WittMultiIndex (slotDepth j) →₀ M.toSubmoduleModel.endomorphismAlgebra
  U_eq : ∀ ξ, (U ξ).1 = evaluateAction co ξ
  inv_eq : ∀ ξ, (U ξ)⁻¹.1 = evaluateAction invCoeffs ξ
  hom : ∀ I h h', G.π h' * co I * G.π h ≠ 0 ∨ G.π h' * invCoeffs I * G.π h ≠ 0 →
    ∀ β, h' β * p ^ j β = h β * p ^ j β + WittCoordinates.slotDegree p I β
  defect_bound : ∀ ξ ε h h' β, h β + c < h' β → G.π h' * ((U ε)⁻¹ * (U ξ)⁻¹ * U (ξ + ε)).1 * G.π h = 0

structure GradedAction (N : ValuedSpace.{0} (PrimeFieldClosure p)) (j : B → ℕ) where
  G : GridProjections N (B → ℕ)
  T : WittCoordinates.WittMultiIndex (slotDepth j) →₀ N.toSubmoduleModel.endomorphismAlgebra
  rep : WittCoordinates.OperatorRepresentation p (PrimeFieldClosure p) T
  homogeneous : ∀ I d, T I * G.π d = G.π (d + WittCoordinates.slotDegree p I) * T I
def scaledCoordinate (p : ℕ) (j : B → ℕ) (D : ℕ) (d : B → ℕ) (β : B) : ℝ := d β / (p : ℝ) ^ (D + j β)
end Geometry

end LinearSystems.Coordinates.GaussianGrid
end

-- Project 11 · P.M31216 · lines 10–15, 19–20, 29–40, 54–60, 154
section
open Filter MeasureTheory
open scoped NNReal BigOperators
namespace PrimeGeometry.Estimates
open LinearSystems LinearSystems.ValuedSpace LinearSystems.SubmoduleModel
open LinearSystems.Coordinates (LatticeExpression)
section Blocks
variable (p : ℕ) [Fact p.Prime] {B : Type} [Fintype B] [DecidableEq B]
variable {p} {j : B → ℕ} {Ω : ValuedSpace.{0} (PrimeFieldClosure p)} {κ : ℝ}
structure FiniteGridLift {M : ValuedSpace.{0} (PrimeFieldClosure p)} {c : ℕ} (w : CellGrid M j c) (s : ℕ) (η : ℝ) where
  N : ValuedSpace.{0} (PrimeFieldClosure p)
  a : GradedAction N j
  lift : M.Sub Unit → N.Sub Unit
  lift_inf : ∀ S S', lift (S ⊓ S') = lift S ⊓ lift S'
  lift_top : lift ⊤ = ⊤
  length : ∀ S, subspaceLength S ≤ subspaceLength (lift S) ∧ subspaceLength (lift S) ≤ (1 + η) * subspaceLength S
  respects_grid : ∀ S, w.G.IsGridStable S → a.G.IsGridStable (lift S)
  le_lift : ∀ d, a.G.gridSpace {d} ≤ lift (w.G.gridSpace {h | ∀ β, h β * p ^ j β ≤ d β + s ∧ d β ≤ h β * p ^ j β + s})
  lift_le : ∀ H, lift (w.G.gridSpace H) ≤ a.G.gridSpace {d | ∃ h ∈ H, ∀ β, h β * p ^ j β ≤ d β + s ∧ d β ≤ h β * p ^ j β + s}
  move : ∀ ε d, (a.G.gridSpace {d}).mapEnd (evaluateAction a.T ε) ≤ lift ((w.G.gridSpace {h | ∀ β, h β * p ^ j β ≤ d β + s}).mapEnd (w.U ε).1)
structure ApproximateAction (X : GaussianModel p Ω j κ) (P : BoxParameters) (D : ℕ) (η : ℝ) where
  N : ValuedSpace.{0} (PrimeFieldClosure p)
  a : GradedAction N j
  L : ApproximateLift X P η a.G (Coordinates.GaussianGrid.scaledCoordinate p j D) 2
  move : ∀ (z : B → ℤ) (T : Finset B) d (c : ℝ), c ≤ ∑ β ∈ T, (P.A + P.Δ - 3 - Coordinates.GaussianGrid.scaledCoordinate p j D d β) →
    (a.G.gridSpace {d}).mapEnd (evaluateAction a.T (integerWittPoint p (PrimeFieldClosure p) z)) ≤ L.lift (X.Y z (nonnegativeIndicator T) 0 c)
end Blocks
end PrimeGeometry.Estimates
end

-- Project 11 · P.M57609 · lines 3–8, 15–16, 21–23, 103, 130
section
open Filter MeasureTheory
open scoped NNReal BigOperators
namespace PrimeGeometry.Estimates
open LinearSystems LinearSystems.ValuedSpace LinearSystems.SubmoduleModel
open LinearSystems.Coordinates (LatticeExpression)
def UniformLiftInput : Prop := ∀ (p : ℕ) [Fact p.Prime] (B : Type) [Fintype B] [DecidableEq B] (j : B → ℕ) (c : ℕ)
  (η : ℝ), 0 < η → ∃ s : ℕ, ∀ (M : ValuedSpace.{0} (PrimeFieldClosure p)) (w : CellGrid M j c), Nonempty (FiniteGridLift w s η)
def ApproximateLiftInput : Prop := ∀ (p : ℕ) [Fact p.Prime] (B : Type) [Fintype B] [DecidableEq B] (j : B → ℕ)
  (Ω : ValuedSpace.{0} (PrimeFieldClosure p)) (κ : ℝ) (X : GaussianModel p Ω j κ) (P : BoxParameters) (c : ℕ) (η : ℝ), 0 < η →
  ∀ᶠ D in atTop, Approximation X D c → Nonempty (ApproximateAction X P D η)
def ApproximateLiftReduction : Prop := UniformLiftInput → TraceInput → ApproximateLiftInput
end PrimeGeometry.Estimates
end

end RationalAbcReading.LocalGeometry
