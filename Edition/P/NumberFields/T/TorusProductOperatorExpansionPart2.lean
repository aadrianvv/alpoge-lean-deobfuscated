/- Reading edition
Combines additive defect and integer action estimates to construct Witt operator
expansions for dimension-preserving images of torus gradings at sufficiently large depths
for odd primes.
-/

import P.NumberFields.G.GaussianWittApproximationCriteriaPart2
import P.CoordinateModels.W.WittTorusProductApproximateAction

open Filter
noncomputable section
namespace ArithmeticCore.NumberFields.CMFieldProperties2.GaussianWittApproximation
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels AuxiliaryTheory.PrimeCoordinates MetricCone

variable {p : ℕ} [Fact p.Prime] {Ω M : FiniteRankModel.{0} (PrimeFieldClosure p)}

private theorem mapped_expansion_of_torus_estimates {n D : ℕ} {c : ℝ} (L : ZMod (p ^ n) → GradingRep Ω) (hL : ∀ z,
    (L z).down2 = (L 0).down2)
    {Φ : Ω.toSubmoduleModel.Hom M.toSubmoduleModel} (h : FiniteRankModel.PreservesDim Φ)
    (valBound2 : ∀ ξ ε, ControlledApprox (unitAction2 ((wittTorusProduct L D ε)⁻¹ * (wittTorusProduct L D ξ)⁻¹ *
        wittTorusProduct L D (ξ + ε)) • (L 0).up) (L 0).up (c / (p : ℝ) ^ D))
    (pt : ∀ z : ℤ, ControlledApprox (unitAction2 (wittTorusProduct L D z) • (L 0).up) (L z).up (c / (p : ℝ) ^ D)) :
    ∃ u : WittOperatorExpansion (fun z => (L z).map h) D c, ∀ ξ, u.U ξ = wittTorusProduct (fun z => (L z).map h) D ξ := by
  obtain ⟨co, hComplement, g, g', hStabEq, hDiagStable⟩ := exists_wittTorusProduct_expansions (fun z =>
      (L z).map h) D fun z => congrArg (mapFilt h) (hL z)
  refine ⟨⟨wittTorusProduct _ D, wittTorusProduct_zero _ D, co, hComplement, g, g', hStabEq, hDiagStable, fun ξ ε =>
      ?_, fun z => ?_⟩, fun _ => rfl⟩
  · have := (approx_mapFilt_iff h).2 (valBound2 ξ ε)
    have inv : ∀ η, Units.map (liftEndo Φ).toMonoidHom (wittTorusProduct L D η)⁻¹ = (wittTorusProduct (fun z => (L z).map h) D η)⁻¹ :=
      fun η => (map_inv _ _).trans (congrArg _ (map_wittTorusProduct L D h η))
    rwa [mapFilt_unitAction, (Units.map _).map_mul, (Units.map _).map_mul, inv, inv, map_wittTorusProduct L D h] at this
  · have := (approx_mapFilt_iff h).2 (pt z)
    rwa [mapFilt_unitAction, map_wittTorusProduct L D h] at this

theorem torus_operator_expansion : TorusOperatorExpansion := by
  intro p _ m Ω M κ X Φ h hp
  obtain ⟨c₁, valBound2⟩ := X.witt_add_defect_approx hp
  obtain ⟨c₂, pt⟩ := X.witt_int_action_approx_uniform hp
  refine ⟨max c₁ c₂, ?_⟩
  filter_upwards [valBound2, pt] with D valBound2 pt
  refine mapped_expansion_of_torus_estimates X.slopeGrading (fun z =>
      (X.slope_grading_down z).trans (X.slope_grading_down 0).symm) h (fun ξ ε => ?_) fun z => ?_
  · exact (valBound2 (ξ, ε)).mono (by gcongr; exact le_max_left _ _)
  · exact (pt z).mono (by gcongr; exact le_max_right _ _)

end ArithmeticCore.NumberFields.CMFieldProperties2.GaussianWittApproximation
