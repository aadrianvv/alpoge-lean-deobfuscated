/- Reading edition
Combines approximate additivity and integer orbit estimates for Witt products to construct
witnesses after dimension-preserving maps and obtains eventual existence for odd primes.
-/

module

public import P.CoordinateModels.A.AffineLineGradingsAndWittExpansions
import P.CoordinateModels.W.WittTorusProductApproximateAction

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.CoordinateModels
open MetricCone AuxiliaryTheory.PrimeCoordinates
variable {p m : ℕ} [Fact p.Prime] {Ω M : FiniteRankModel.{0} (PrimeFieldClosure p)} {κ : ℝ}

private theorem mapped_witt_witness_of_estimates {n D : ℕ} {c : ℝ} (L : ZMod (p ^ n) → GradingRep Ω) (hL : ∀ z, (L z).down2 = (L 0).down2)
    {Φ : Ω.toSubmoduleModel.Hom M.toSubmoduleModel} (h : FiniteRankModel.PreservesDim Φ)
    (valBound2 : ∀ ξ ε, ControlledApprox (unitAction2 ((wittTorusProduct L D ε)⁻¹ * (wittTorusProduct L D ξ)⁻¹ *
        wittTorusProduct L D (ξ + ε)) • (L 0).up) (L 0).up (c / (p : ℝ) ^ D))
    (pt : ∀ z : ℤ, ControlledApprox (unitAction2 (wittTorusProduct L D z) • (L 0).up) (L z).up (c / (p : ℝ) ^ D)) :
    Nonempty (WittOperatorExpansion (fun z => (L z).map h) D c) := by
  obtain ⟨co, hComplement, g, g', hStabEq, hDiagStable⟩ := exists_wittTorusProduct_expansions (fun z =>
      (L z).map h) D fun z => congrArg (mapFilt h) (hL z)
  refine ⟨⟨wittTorusProduct _ D, wittTorusProduct_zero _ D, co, hComplement, g, g', hStabEq, hDiagStable, fun ξ ε => ?_, fun z => ?_⟩⟩
  · have := (approx_mapFilt_iff h).2 (valBound2 ξ ε)
    have inv : ∀ η, Units.map (liftEndo Φ).toMonoidHom (wittTorusProduct L D η)⁻¹ = (wittTorusProduct (fun z => (L z).map h) D η)⁻¹ :=
      fun η => (map_inv _ _).trans (congrArg _ (map_wittTorusProduct L D h η))
    rwa [mapFilt_unitAction, (Units.map _).map_mul, (Units.map _).map_mul, inv, inv, map_wittTorusProduct L D h] at this
  · have := (approx_mapFilt_iff h).2 (pt z)
    rwa [mapFilt_unitAction, map_wittTorusProduct L D h] at this

theorem exists_eventually_mapped_witt_witness (hp : p ≠ 2) (X : TorusOrbits m Ω κ) {Φ :
    Ω.toSubmoduleModel.Hom M.toSubmoduleModel} (h : FiniteRankModel.PreservesDim Φ) :
    ∃ c : ℝ, ∀ᶠ D in atTop, Nonempty (WittOperatorExpansion (n := m + 1) (fun z => (X.slopeGrading z).map h) D c) := by
  obtain ⟨c₁, valBound2⟩ := X.witt_add_defect_approx hp
  obtain ⟨c₂, pt⟩ := X.witt_int_action_approx_uniform hp
  refine ⟨max c₁ c₂, ?_⟩
  filter_upwards [valBound2, pt] with D valBound2 pt
  refine mapped_witt_witness_of_estimates X.slopeGrading (fun z =>
      (X.slope_grading_down z).trans (X.slope_grading_down 0).symm) h (fun ξ ε => ?_) fun z => ?_
  · exact (valBound2 (ξ, ε)).mono (by gcongr; exact le_max_left _ _)
  · exact (pt z).mono (by gcongr; exact le_max_right _ _)

end AuxiliaryTheory.CoordinateModels
