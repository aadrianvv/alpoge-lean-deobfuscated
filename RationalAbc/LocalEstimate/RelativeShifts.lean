import RationalAbc.LocalEstimate.RelativeImages
import RationalAbc.LocalEstimate.LatticeFiltrations

/-!
# Shifts on a grid of projections

Project 11, P.M32817 and P.M57609. Reading of Alpöge–Anonymous–Claude.
If an operator sends the i-th block into the φ(i)-th block, it sends
a union of blocks into the corresponding image. The one-coordinate
kernel estimate will use this for powers of a shift. Its conclusion
retains the tail term, the widened box and the lift error separately.
-/

noncomputable section

namespace RationalAbcReading.LocalGeometry

open LinearSystems.Coordinates.GaussianGrid LinearSystems.Coordinates.WittCoordinates

open LinearSystems.Coordinates (LatticeExpression)

-- Project 11 · P.M32817 · lines 9–16, 23–24, 93–97
section
open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
namespace LinearSystems.Coordinates.GaussianGrid
open ValuedSpace SubmoduleModel

variable {K : Type} [Field K] {M : ValuedSpace.{0} K}

namespace GridProjections
variable {ι : Type} (G : GridProjections M ι)
theorem mapEnd_gridSpace_le_image {f : M.toSubmoduleModel.endomorphismAlgebra} {φ : ι → ι} (h : ∀ i, f * G.π i = G.π (φ i) * f * G.π i)
    (s : Set ι) : (G.gridSpace s).mapEnd f ≤ G.gridSpace (φ '' s) := by
  refine G.mapEnd_gridSpace_le fun i hi => ?_
  rw [gridSpace, G.projectGrid_singleton, ← Sub.mapEnd_mul, h i, mul_assoc, ← G.projectGrid_singleton (φ i)]
  refine le_trans ?_ (G.gridSpace_mono (s := {φ i}) fun _ e _ => ⟨i, hi, e.symm⟩)
  exact (Sub.mapEnd_mul _ _ ⊤).trans_le ((Sub.gc_mapEnd_comapEnd _).monotone_l le_top)
end GridProjections
end LinearSystems.Coordinates.GaussianGrid
end

-- Project 11 · P.M57609 · lines 3–8, 44–50, 63–68, 108–109, 130
section
open Filter MeasureTheory
open scoped NNReal BigOperators
namespace PrimeGeometry.Estimates
open LinearSystems LinearSystems.ValuedSpace LinearSystems.SubmoduleModel
open LinearSystems.Coordinates (LatticeExpression)
def BoxMeasureBounds : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (n : ℕ) (a e σ : ℝ) (P : BoxParameters),
  (∀ l, dep l ≤ n) → ScaleConditions (Fintype.card (Coordinate dep)) n a e σ → P = boxParameters (Fintype.card (Coordinate dep)) n a e σ →
  ∃ v : ℝ, 2 * gaussianMassConstant dep n a e ≤ v ∧
    v ≤ (gaussianPairs (slotLevel dep) (σ ^ 2)).real (P.truncatedStrip ∩ {ω | ∀ β, P.Δ + 6 ≤ P.y ω β ∧ P.y ω β < 2 * P.Δ}) ∧
    (∀ I : Finset (Coordinate dep), (gaussianPairs (slotLevel dep) (σ ^ 2)).real (P.truncatedStrip ∩ {ω | ∀ β,
      P.y ω β - (if β ∈ I then (⌈P.N⌉₊ : ℝ) else 0) ∈ Set.Icc P.Δ (2 * P.Δ + 6)}) ≤ 3 * v) ∧
    (gaussianPairs (slotLevel dep) (σ ^ 2)).real {ω | ∃ β, P.R ≤ (ω β).2} ≤ 1 / σ
def CoordinateKernelEstimate : Prop := ForAllScaledModels fun p _ _ _ _ dep _ a _ σ S _ P => ∀ (I : Finset (Coordinate dep)), ∀ β ∉ I,
  subspaceLength (S.Z.G.gridSpace {t | ∀ β', coordinateWeight p t β' - (if β' ∈ I then (⌈P.N⌉₊ : ℝ) else 0) ∈ Set.Ico (P.Δ + 3) (2 * P.Δ + 3)} ⊓
           Sub.comapEnd (S.Z.ν β ^ (p ^ β.1.2 * ⌈P.N⌉₊)) ⊥) ≤
    Real.exp (-(a - 1) ^ 2 / 4) * (gaussianPairs (slotLevel dep) (σ ^ 2)).real (P.truncatedStrip ∩ {ω | ∀ β',
      P.y ω β' - (if β' ∈ I then (⌈P.N⌉₊ : ℝ) else 0) ∈ Set.Icc P.Δ (2 * P.Δ + 6)}) +
    (gaussianPairs (slotLevel dep) (σ ^ 2)).real {ω | ∃ β', P.R ≤ (ω β').2} + 1 / (2 * σ)
def CoordinateKernelInput : Prop := ScaleInequalities → LiftLengthInput → CoordinateKernelEstimate
def BoxKernelInput : Prop := ScaleInequalities → BoxMeasureBounds → CoordinateKernelEstimate → BoxKernelEstimate
end PrimeGeometry.Estimates
end

end RationalAbcReading.LocalGeometry
