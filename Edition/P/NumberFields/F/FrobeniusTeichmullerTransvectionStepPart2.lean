/- Reading edition
Records that Frobenius iterates commute with Teichmüller lifts, that geometric
approximation limits are unique, and combines these facts to derive the transvection step
statement for saturated filtrations.
-/

import P.NumberFields.I.InterlacingPairWitnessReductionPart2
import P.NumberFields.W.WittTorusApproximationOfThreePointFibersPart2
import P.NumberFields.T.ThreePointDegreeAndLocalPairingBoundsPart2
import P.NumberFields.D.DepthWeightShearsAndBlockGramFormulasPart2

open Filter
open scoped NNReal BigOperators OnePoint
noncomputable section
open AuxiliaryTheory AuxiliaryTheory.EffectiveMixedShimuraModelForm MetricCone AuxiliaryTheory.CoordinateModels AuxiliaryTheory.PrimeCoordinates

namespace ArithmeticCore.NumberFields.AuxiliaryEstimates.SaturatedFiltration.IdentityDepthWitnessOfBlockTorus

variable {p : ℕ} [Fact p.Prime]

theorem extended_degree_hom_le {M M' : FiniteRankModel.{0} (PrimeFieldClosure p)} {Λ : LocalModels.FrobeniusData (PrimeFieldClosure p)} (φ : M.toSubmoduleModel.Hom M'.toSubmoduleModel) (hφ : FiniteRankModel.PreservesDim φ)
    (c : LocalModels.ProjectiveFiltration Λ M) : (c.hom φ (hφ Unit)).extendedDegree ≤ c.extendedDegree :=
  MeasureTheory.lintegral_mono fun a => by
    simp only [LocalModels.ProjectiveFiltration.hom, Filtration2.step_map]
    exact LocalModels.ApproximableFamily.degree_hom_le _ _ _

theorem frobenius_iterate_teichmuller (k : ℕ) (u : PrimeFieldClosure p) :
    (WittVector.frobenius)^[k] (WittVector.teichmuller p u) = WittVector.teichmuller p (u ^ p ^ k) := by
  induction k generalizing u with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih]
    ext i
    rw [WittVector.coeff_frobenius_charP]
    rcases i with _ | i
    · rw [WittVector.teichmuller_coeff_zero, WittVector.teichmuller_coeff_zero, ← pow_mul, ← pow_succ]
    · rw [WittVector.teichmuller_coeff_pos _ _ _ i.succ_pos, WittVector.teichmuller_coeff_pos _ _ _ i.succ_pos,
        zero_pow (Fact.out : p.Prime).ne_zero]

theorem frobenius_iterate_teichmuller_inverse (k : ℕ) (t : PrimeFieldClosure p) :
    (WittVector.frobenius)^[k] (WittVector.teichmuller p (inverseIterateFrobenius k t)) = WittVector.teichmuller p t := by
  rw [frobenius_iterate_teichmuller, inverseIterateFrobenius, ← iterateFrobenius_def, ← iterateFrobeniusEquiv_apply,
    RingEquiv.apply_symm_apply]

theorem eq_of_has_geometric_approximation_const (lim : FiltrationApproximationLaws) {M : FiniteRankModel.{0} (PrimeFieldClosure p)} {x y : M.F} (h : HasGeometricApproximation p (fun _ => x) y) :
    x = y :=
  (lim p M fun _ => x).2.1 x y ⟨0, Eventually.of_forall fun _ => by simpa using ControlledApprox.refl2 x le_rfl⟩ h

end ArithmeticCore.NumberFields.AuxiliaryEstimates.SaturatedFiltration.IdentityDepthWitnessOfBlockTorus

namespace ArithmeticCore.NumberFields.AuxiliaryEstimates.SaturatedFiltration
open IdentityDepthWitnessOfBlockTorus WittTorusCoordinateApproximation hLift31 TransvectionBaseCase

open Classical in
theorem transvection_step_holds : IdentityDepthWitnessOfBlockTorus := by
  intro lim limitParam p _ _ W n ζ ξ κ hn hp ex rule tr fr act A _ _ Z α γ j F hαγ hPairCondition
  obtain ⟨b, hb⟩ := act (fun _ : Unit => (j : ℕ)) (fun _ => j.2) (pairCoordinates Z α γ) (pairCoordinates_nondegenerate hPairCondition hαγ)
  set X := b.X ()
  have hX : WordCongruenceApproximation X := limitParam p _ _ _ X hp
  have hMapUpEqMapFilt : ((X.slopeGrading 0).map (b.size2 ())).up = mapFilt (b.size2 ()) (X.ζ (toFamily2 (basisVector 0))) := by
    simp [GradingRep.map, TorusOrbits.slope_grading_up, CoordinateModels.linearCombo]
  have fibre : ∀ t : PrimeFieldClosure p, mapFilt (b.size2 ()) (TwistedBlockOrbits.orbitPoint2 X 0 1 (t : OnePoint (PrimeFieldClosure p))) =
      ξ Z (rowShear α γ (WittVector.teichmuller p t) 1) (adjacentPairWeights α γ j) := by
    intro t
    rw [transvection_value_split fr hPairCondition hαγ, ← mapped_scaled_basis_true b fr hPairCondition]
    obtain ⟨c₂, hc₂⟩ := hb () (WittVector.teichmuller p t)
    by_cases ht : t = 0
    · subst ht
      have h0 : mapFilt (b.size2 ()) (X.ζ (toFamily2 (basisVector 0))) =
          ξ (pairCoordinates Z α γ) (blockPairRow () (WittVector.teichmuller p 0)) (Pi.single ((), j) 1) := by
        refine eq_of_has_geometric_approximation_const lim ⟨c₂, hc₂.mono fun D hD => ?_⟩
        have := hD 0 (by rw [WittVector.teichmuller_zero]; exact Function.iterate_fixed (map_zero _) _)
        rwa [wittTorusProduct_zero, map_one, one_smul, hMapUpEqMapFilt] at this
      rw [fin_coord_zero_eq_basis_box, mapFilt, FiniteRankModel.isoTransfer_add, ← mapFilt, ← mapFilt, h0]
    · obtain ⟨c₁, hc₁⟩ := fin_coord_approx_of_word_congruence X hp hX (Units.mk0 t ht)
      refine (eq_of_has_geometric_approximation_const lim ⟨c₂ + c₁, (hc₂.and hc₁).mono fun D ⟨h₂, h₁⟩ => ?_⟩).symm
      have e₂ := (h₂ _ (frobenius_iterate_teichmuller_inverse (D + j) t)).symm.box (ControlledApprox.refl2 (mapFilt (b.size2 ())
        ((b.X ()).ζ (toFamily2 ((p : ZMod (p ^ ((j : ℕ) + 1))) • basisVector 1)))) le_rfl)
      have e₁ := (approx_mapFilt_iff (b.size2 ())).2 h₁
      rw [mapFilt, FiniteRankModel.isoTransfer_add, ← mapFilt, ← mapFilt, map_filt_witt_torus_smul, ← hMapUpEqMapFilt] at e₁
      refine (e₂.trans e₁).mono (le_of_eq ?_)
      ring
  have hTeichZeroOne : rowShear α γ (WittVector.teichmuller p (0 : PrimeFieldClosure p)) (1 : Matrix A A (ResidueClosureWittVectors p)) = 1 := by
    ext x l
    simp [rowShear, inverseBasisMatrix, WittVector.teichmuller_zero]
  have hMapFiltEqXi : mapFilt (b.size2 ()) (TwistedBlockOrbits.orbitPoint2 X 0 1 ((0 : PrimeFieldClosure p) : OnePoint (PrimeFieldClosure p))) = ξ Z 1 (adjacentPairWeights α γ j) := by
    rw [fibre, hTeichZeroOne]
  have hXiImageEq : norm2 (hLift31.saturated_of_lift_base X) = norm2 (ξ Z 1 (adjacentPairWeights α γ j)) := by
    rw [← hMapFiltEqXi, mapFilt, norm_map_filtration, ← hLift31.model_generic_fiber_eq_star, LocalModels.ProjectiveFiltration.normFromZero_genericFiber]
  have hMapFiltPreservesPairing : ∀ x y : (b.Ω ()).F, pairing2 x y = pairing2 (mapFilt (b.size2 ()) x) (mapFilt (b.size2 ()) y) := fun x y =>
    (FiniteRankModel.inner_isoTransfer _ _ x y).symm
  obtain ⟨g₁, g₂, g₃⟩ := gram_single_depthWeight (j := j) fr hPairCondition hαγ
  have hsum : pairing2 (X.coordGrading 0).up (TwistedBlockOrbits.orbitPoint2 X 0 1 ((0 : PrimeFieldClosure p) : OnePoint (PrimeFieldClosure p))) +
      pairing2 (X.coordGrading 0).down2 (TwistedBlockOrbits.orbitPoint2 X 0 1 ∞) ≤ κ := by
    have of_equiv2 : pairing2 (TwistedBlockOrbits.orbitPoint2 X 0 1 ∞) (X.coordGrading 0).up + pairing2 (TwistedBlockOrbits.orbitPoint2 X 0 1 ∞) (X.coordGrading 0).down2 ≤ 0 := by
      have := inner_box_left_of_compatible (TwistedBlockOrbits.orbitPoint2 X 0 1 ∞) (X.coordGrading 0).up (X.coordGrading 0).down2
      rwa [(X.coordGrading 0).of_equiv2, inner_zero_right2] at this
    rw [inner_comm (X.coordGrading 0).down2, hMapFiltPreservesPairing, TorusOrbits.coordGrading_up, mapped_basis_zero_eq_single b fr hPairCondition, hMapFiltEqXi, g₁]
    rw [inner_comm, hMapFiltPreservesPairing (X.coordGrading 0).up, TorusOrbits.coordGrading_up, mapped_basis_zero_eq_single b fr hPairCondition, fin_coord_infty_eq_basis_box, mapped_sum_eq_swapped b fr hPairCondition, g₂] at of_equiv2
    rw [fin_coord_infty_eq_basis_box]
    linarith
  have hgen : ∃ a c : PrimeFieldClosure p, a ≠ c ∧ a ≠ 0 ∧ a ≠ 1 ∧ c ≠ 0 ∧ c ≠ 1 ∧
      κ ≤ norm2 (hLift31.saturated_of_lift_base X) ^ 2 - pairing2 (TwistedBlockOrbits.orbitPoint2 X 0 1 (a : PrimeFieldClosure p)) (TwistedBlockOrbits.orbitPoint2 X 0 1 (c : PrimeFieldClosure p)) := by
    obtain ⟨a, ha⟩ := Infinite.exists_notMem_finset ({0, 1} : Finset (PrimeFieldClosure p))
    obtain ⟨c, hc⟩ := Infinite.exists_notMem_finset ({0, 1, a} : Finset (PrimeFieldClosure p))
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at ha hc
    refine ⟨a, c, Ne.symm hc.2.2, ha.1, ha.2, hc.1, hc.2.1, ?_⟩
    rw [hMapFiltPreservesPairing, fibre, fibre, gram_distinct_teichmuller fr hPairCondition hαγ (Ne.symm hc.2.2), hXiImageEq, g₃]
    linarith
  obtain ⟨fin, dg, con⟩ := hLift31.model_degree_and_pairing_bounds X (fin_coord_infty_eq_basis_box X) hsum hgen
  have hMapFiltCompatibility := extended_degree_hom_le (b.φ ()) (b.size2 ()) (hLift31.saturated_of_lift_base X)
  refine ⟨(hLift31.saturated_of_lift_base X).hom (b.φ ()) (b.size2 () Unit), ne_top_of_le_ne_top fin hMapFiltCompatibility, ?_, ∅, Finset.disjoint_empty_left F,
    fun t _ t' ht' => ?_⟩
  · rw [mass_depthWeight_sub hαγ]
    exact (ENNReal.toReal_mono fin hMapFiltCompatibility).trans dg
  · have hf : ((hLift31.saturated_of_lift_base X).hom (b.φ ()) (b.size2 () Unit)).eval2 (t : OnePoint (PrimeFieldClosure p)) =
        ξ Z (rowShear α γ t' 1) (adjacentPairWeights α γ j) := by
      rw [LocalModels.ProjectiveFiltration.generic_fiber_hom, hLift31.model_generic_fiber_eq_star, ← mapFilt, fibre, value_eq_teichmuller_transvection fr hPairCondition hαγ t', ht']
    refine ⟨hf, ?_⟩
    have key : norm2 (hLift31.saturated_of_lift_base X) ^ 2 ≤
        ((hLift31.saturated_of_lift_base X).hom (b.φ ()) (b.size2 () Unit)).localPairing t (((hLift31.saturated_of_lift_base X).hom (b.φ ()) (b.size2 () Unit)).eval2 t) := by
      rw [LocalModels.ProjectiveFiltration.generic_fiber_hom, LocalModels.ProjectiveFiltration.local_pairing_hom]
      exact con t
    rw [hf, hXiImageEq] at key
    exact key

end ArithmeticCore.NumberFields.AuxiliaryEstimates.SaturatedFiltration
