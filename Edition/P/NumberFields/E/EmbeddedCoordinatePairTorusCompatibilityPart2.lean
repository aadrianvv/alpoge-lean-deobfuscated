/- Reading edition
Proves nondegeneracy of the embedded coordinate pair and identifies coordinate updates
with shears to establish column torus compatibility for mapped orbit gradings.
-/

import P.NumberFields.W.WittProductApproximationReductionsPart2

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields.AuxiliaryEstimates
open AuxiliaryTheory AuxiliaryTheory.EffectiveMixedShimuraModelForm MetricCone AuxiliaryTheory.CoordinateModels
    ArithmeticCore.NumberFields
open AuxiliaryTheory.PrimeCoordinates (PrimeFieldClosure LevelVector LinearGroup basisVector ResidueClosureModel
    WeightedSupportSystem Core)

variable {p o : ℕ}

private theorem coord_pair_zero_nondegenerate [Fact p.Prime] (ι : ℕ ↪ ℕ) :
    Uniform2 (fun ω b => shearedPair (coordForm ι (basisVector 0 : LevelVector p o)) (coordForm ι (basisVector 1 :
        LevelVector p o)) 0 b ω) := by
  have h := (coord_forms_nondegenerate (ι := ι) (1 : LinearGroup p o) 2).comp
    (PrimeCoordinates.uniform_fibers_equiv (Equiv.arrowCongr finTwoEquiv (Equiv.refl (ZMod (p ^ (o + 1))))))
  convert h using 1
  funext ω b
  cases b <;> simp [shearedPair, PrimeCoordinates.survives, Equiv.arrowCongr, finTwoEquiv]

private theorem update_coord_pair_eq_shear (ι : ℕ ↪ ℕ) (z : ZMod (p ^ (o + 1))) :
    Function.update (fun k : Bool => coordForm ι (basisVector k.toNat : LevelVector p o)) false
      (coordForm ι (∑ k : Bool, (if k then z else 1) • basisVector k.toNat : LevelVector p o)) =
      shearedPair (coordForm ι (basisVector 0 : LevelVector p o)) (coordForm ι (basisVector 1 : LevelVector p o)) z := by
  funext b ω
  simp only [Fintype.sum_bool, coordForm, PrimeCoordinates.linear_form_add, PrimeCoordinates.linear_form_smul]
  cases b <;> simp [shearedPair, add_comm]

private theorem linear_combo_pair_eq_to_family_sum (z : ZMod (p ^ (o + 1))) :
    linearCombo (basisVector 0 + z • basisVector 1 : LevelVector p o) (o + 1) = toFamily2 (∑ k : Bool,
        (if k then z else 1) • basisVector k.toNat : LevelVector p o) := by
  simp [linearCombo, toFamily2, add_comm]

theorem embedded_coord_pair_compatibility : EmbeddedCoordPairCompatibility := by
  intro p _ _ W _ D S U lam o hU hI ok ξ ι Ω X φ hφ hξ val
  refine ⟨coord_pair_zero_nondegenerate ι, fun z => ?_⟩
  let i : Bool ↪ ℕ := ⟨Bool.toNat, fun a b h => by cases a <;> cases b <;> simp_all⟩
  obtain ⟨N, hN, up, down2⟩ := hξ.1.2 ι i false (fun k => if k then z else 1) rfl
  have hNX : N = (X.slopeGrading z).map hφ := by
    refine GradingRep.ext ?_ ?_
    · rw [up]
      change _ = mapFilt hφ (X.slopeGrading z).up
      rw [TorusOrbits.slope_grading_up, mapFilt, val _ (.inl (linePoint_fg _ _)), linear_combo_pair_eq_to_family_sum]
      rfl
    · rw [down2]
      change _ = mapFilt hφ (X.slopeGrading z).down2
      rw [TorusOrbits.slope_grading_down, mapFilt, val _ (.inr (cofinite_hyp _ _))]
      rfl
  rw [← hNX, ← update_coord_pair_eq_shear ι z]
  exact hN

end ArithmeticCore.NumberFields.AuxiliaryEstimates
