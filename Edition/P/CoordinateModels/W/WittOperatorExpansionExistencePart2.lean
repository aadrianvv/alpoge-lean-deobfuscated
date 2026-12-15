/- Reading edition
Builds Witt operator expansions from torus products whose additivity and integer-point
errors are controlled at scale c/pᴰ. For odd p, these expansions exist eventually for
torus orbit data.
-/

module

public import P.CoordinateModels.A.AffineLineGradingsAndWittCoefficientBoundsPart2
import P.CoordinateModels.W.WittShearWordProductsPart2

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.CoordinateModels
open MetricCone AuxiliaryTheory.PrimeCoordinates
variable {p m : ℕ} [Fact p.Prime] {Ω M : FiniteRankModel.{0} (PrimeFieldClosure p)} {κ : ℝ}

private theorem mapped_witt_witness_of_estimates {n D : ℕ} {c : ℝ} (L : ZMod (p ^ n) → GradingRep Ω)
    (hL : ∀ z, (L z).down2 = (L 0).down2)
    {Φ : Ω.toSubmoduleModel.Hom M.toSubmoduleModel} (h : FiniteRankModel.PreservesDim Φ)
    (valBound2 : ∀ ξ ε, ControlledApprox (unitAction2 ((wittTorusProduct L D ε)⁻¹ * (wittTorusProduct L D ξ)⁻¹ * wittTorusProduct L D (ξ + ε)) • (L 0).up)
      (L 0).up (c / (p : ℝ) ^ D))
    (pt : ∀ z : ℤ, ControlledApprox (unitAction2 (wittTorusProduct L D z) • (L 0).up) (L z).up (c / (p : ℝ) ^ D)) :
    Nonempty (WittOperatorExpansion (fun z => (L z).map h) D c) := by
  obtain ⟨co, hComplement, g, g', hStabEq, hDiagStable⟩ :=
    exists_wittTorusProduct_expansions (fun z => (L z).map h) D fun z => congrArg (mapFilt h) (hL z)
  refine ⟨⟨wittTorusProduct _ D, wittTorusProduct_zero _ _, co, hComplement, g, g', hStabEq, hDiagStable, fun ξ ε => ?_, fun z => ?_⟩⟩
  · change ControlledApprox (_ • mapFilt h (L 0).up) (mapFilt h (L 0).up) _
    rw [← map_wittTorusProduct L D h, ← map_wittTorusProduct L D h, ← map_wittTorusProduct L D h, ← map_inv, ← map_inv, ← map_mul,
      ← map_mul, ← mapFilt_unitAction, approx_mapFilt_iff]
    exact valBound2 ξ ε
  · change ControlledApprox (_ • mapFilt h (L 0).up) (mapFilt h (L z).up) _
    rw [← map_wittTorusProduct L D h, ← mapFilt_unitAction, approx_mapFilt_iff]
    exact pt z

theorem exists_eventually_mapped_witt_witness (hp : p ≠ 2) (X : TorusOrbits m Ω κ) {Φ : Ω.toSubmoduleModel.Hom M.toSubmoduleModel} (h : FiniteRankModel.PreservesDim Φ) :
    ∃ c : ℝ, ∀ᶠ D in atTop, Nonempty (WittOperatorExpansion (n := m + 1) (fun z => (X.slopeGrading z).map h) D c) := by
  obtain ⟨c₁, h₁⟩ := X.witt_add_defect_approx hp
  obtain ⟨c₂, h₂⟩ := X.witt_int_action_approx_uniform hp
  refine ⟨max c₁ c₂, (h₁.and h₂).mono fun D hD => mapped_witt_witness_of_estimates X.slopeGrading
    (fun z => (X.slope_grading_down z).trans (X.slope_grading_down 0).symm) h
    (fun ξ ε => (hD.1 (ξ, ε)).mono (by gcongr; apply le_max_left))
    fun z => (hD.2 z).mono (by gcongr; apply le_max_right)⟩

end AuxiliaryTheory.CoordinateModels
