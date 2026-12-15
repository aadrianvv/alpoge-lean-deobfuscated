/- Reading edition
Develops tail sums of weight vectors and the ray cut family dominated by interlacing
weights, records Frobenius iterates of Teichmüller lifts, and assembles these inputs into
the transvection step statement.
-/

import P.NumberFields.D.DepthWeightWitnessReductions
import P.NumberFields.W.WittTorusAndThreePointFiltrationBounds
import P.NumberFields.T.TransvectionBaseCaseWeights
import P.NumberFields.D.DepthWitnessAndRowGramImplications
import P.NumberFields.P.PairedRowShearsAndTwoRowGramBounds

section

open Filter
open scoped NNReal BigOperators OnePoint
noncomputable section
open AuxiliaryTheory AuxiliaryTheory.EffectiveMixedShimuraModelForm MetricCone AuxiliaryTheory.CoordinateModels AuxiliaryTheory.PrimeCoordinates

namespace ArithmeticCore.NumberFields.AuxiliaryEstimates.SaturatedFiltration.IdentityDepthWitnessOfBlockTorus

variable {p : ℕ} [Fact p.Prime]

theorem extended_degree_hom_le {M M' : FiniteRankModel.{0} (PrimeFieldClosure p)} {Λ : LocalModels.FrobeniusData (PrimeFieldClosure p)} (φ : M.toSubmoduleModel.Hom M'.toSubmoduleModel)
    (hφ : FiniteRankModel.PreservesDim φ)
    (c : LocalModels.ProjectiveFiltration Λ M) : (c.hom φ (hφ Unit)).extendedDegree ≤ c.extendedDegree :=
  MeasureTheory.lintegral_mono fun a => by
    simp only [LocalModels.ProjectiveFiltration.hom, Filtration2.step_map]
    exact LocalModels.ApproximableFamily.degree_hom_le _ _ _

theorem frobenius_iterate_teichmuller (k : ℕ) (u : PrimeFieldClosure p) :
    (WittVector.frobenius)^[k] (WittVector.teichmuller p u) =
        WittVector.teichmuller p (u ^ p ^ k) := by
  induction k generalizing u with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih]
    ext i
    rw [WittVector.coeff_frobenius_charP]
    rcases i with _ | i
    · rw [WittVector.teichmuller_coeff_zero, WittVector.teichmuller_coeff_zero, ← pow_mul,
          ← pow_succ]
    · rw [WittVector.teichmuller_coeff_pos _ _ _ i.succ_pos,
          WittVector.teichmuller_coeff_pos _ _ _ i.succ_pos,
        zero_pow (Fact.out : p.Prime).ne_zero]

theorem frobenius_iterate_teichmuller_inverse (k : ℕ) (t : PrimeFieldClosure p) :
    (WittVector.frobenius)^[k] (WittVector.teichmuller p (inverseIterateFrobenius k t)) =
        WittVector.teichmuller p t := by
  rw [frobenius_iterate_teichmuller, inverseIterateFrobenius, ← iterateFrobenius_def, ← iterateFrobeniusEquiv_apply,
    RingEquiv.apply_symm_apply]

theorem eq_of_has_geometric_approximation_const (lim : FiltrationApproximationLaws) {M : FiniteRankModel.{0} (PrimeFieldClosure p)} {x y : M.F}
    (h : HasGeometricApproximation p (fun _ => x) y) :
    x = y :=
  (lim p M fun _ => x).2.1 x y ⟨0, Eventually.of_forall
      fun _ => by simpa using ControlledApprox.refl2 x le_rfl⟩ h

end ArithmeticCore.NumberFields.AuxiliaryEstimates.SaturatedFiltration.IdentityDepthWitnessOfBlockTorus

namespace ArithmeticCore.NumberFields.AuxiliaryEstimates.SaturatedFiltration
open IdentityDepthWitnessOfBlockTorus WittTorusCoordinateApproximation ThreePointModelBounds TransvectionBaseCase

open Classical in
theorem transvection_step_holds : IdentityDepthWitnessOfBlockTorus := by
  intro lim limitParam p _ _ W n ζ ξ κ hn hp ex rule tr fr act A _ _ Z α γ j F hαγ hDataZ
  obtain ⟨b, hb⟩ := act (fun _ : Unit => (j : ℕ)) (fun _ => j.2) (pairCoordinates Z α γ)
      (pairCoordinates_nondegenerate hDataZ hαγ)
  set X := b.X ()
  have hX : WordCongruenceApproximation X := limitParam p _ _ _ X hp
  have hMapUpEqMapFilt : ((X.slopeGrading 0).map (b.size2 ())).up = mapFilt (b.size2 ()) (X.ζ (toFamily2 (basisVector 0))) := by
    simp [GradingRep.map, TorusOrbits.slope_grading_up, CoordinateModels.linearCombo]
  have fibre : ∀ t : PrimeFieldClosure p, mapFilt (b.size2 ()) (TwistedBlockOrbits.orbitPoint2 X 0 1 (t : OnePoint (PrimeFieldClosure p))) =
      ξ Z (rowShear α γ (WittVector.teichmuller p t) 1) (adjacentPairWeights α γ j) := by
    intro t
    rw [transvection_value_split fr hDataZ hαγ, ← mapped_scaled_basis_true b fr hDataZ]
    obtain ⟨c₂, hc₂⟩ := hb () (WittVector.teichmuller p t)
    by_cases ht : t = 0
    · subst ht
      have h0 : mapFilt (b.size2 ()) (X.ζ (toFamily2 (basisVector 0))) =
          ξ (pairCoordinates Z α γ) (blockPairRow () (WittVector.teichmuller p 0)) (Pi.single ((), j) 1) := by
        refine eq_of_has_geometric_approximation_const lim ⟨c₂, hc₂.mono fun D hD => ?_⟩
        have := hD 0 (by rw [WittVector.teichmuller_zero]; exact Function.iterate_fixed
                           (map_zero _) _)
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
  have hDimPointEq : mapFilt (b.size2 ()) (TwistedBlockOrbits.orbitPoint2 X 0 1 ((0 : PrimeFieldClosure p) : OnePoint (PrimeFieldClosure p))) =
      ξ Z 1 (adjacentPairWeights α γ j) := by
    rw [fibre, hTeichZeroOne]
  have hXiImageEq : norm2 (ThreePointModelBounds.saturated_of_lift_base X) = norm2 (ξ Z 1 (adjacentPairWeights α γ j)) := by
    rw [← hDimPointEq, mapFilt, norm_map_filtration, ← ThreePointModelBounds.model_generic_fiber_eq_star, LocalModels.ProjectiveFiltration.normFromZero_genericFiber]
  have hMapFiltPreservesPairing : ∀ x y : (b.Ω ()).F, pairing2 x y = pairing2 (mapFilt (b.size2 ()) x) (mapFilt (b.size2 ()) y) := fun x y =>
    (FiniteRankModel.inner_isoTransfer _ _ x y).symm
  obtain ⟨g₁, g₂, g₃⟩ := gram_single_depthWeight (j := j) fr hDataZ hαγ
  have hsum : pairing2 (X.coordGrading 0).up (TwistedBlockOrbits.orbitPoint2 X 0 1 ((0 : PrimeFieldClosure p) : OnePoint (PrimeFieldClosure p))) +
      pairing2 (X.coordGrading 0).down2 (TwistedBlockOrbits.orbitPoint2 X 0 1 ∞) ≤ κ := by
    have of_equiv2 : pairing2 (TwistedBlockOrbits.orbitPoint2 X 0 1 ∞) (X.coordGrading 0).up + pairing2 (TwistedBlockOrbits.orbitPoint2 X 0 1 ∞)
        (X.coordGrading 0).down2 ≤ 0 := by
      have := inner_box_left_of_compatible (TwistedBlockOrbits.orbitPoint2 X 0 1 ∞) (X.coordGrading 0).up (X.coordGrading 0).down2
      rwa [(X.coordGrading 0).of_equiv2, inner_zero_right2] at this
    rw [inner_comm (X.coordGrading 0).down2, hMapFiltPreservesPairing, TorusOrbits.coordGrading_up, mapped_basis_zero_eq_single b fr hDataZ, hDimPointEq, g₁]
    rw [inner_comm, hMapFiltPreservesPairing (X.coordGrading 0).up, TorusOrbits.coordGrading_up, mapped_basis_zero_eq_single b fr hDataZ, fin_coord_infty_eq_basis_box, mapped_sum_eq_swapped b fr hDataZ,
        g₂] at of_equiv2
    rw [fin_coord_infty_eq_basis_box]
    linarith
  have hgen : ∃ a c : PrimeFieldClosure p, a ≠ c ∧ a ≠ 0 ∧ a ≠ 1 ∧ c ≠ 0 ∧ c ≠ 1 ∧
      κ ≤ norm2 (ThreePointModelBounds.saturated_of_lift_base X) ^ 2 - pairing2 (TwistedBlockOrbits.orbitPoint2 X 0 1 (a : PrimeFieldClosure p))
          (TwistedBlockOrbits.orbitPoint2 X 0 1 (c : PrimeFieldClosure p)) := by
    obtain ⟨a, ha⟩ := Infinite.exists_notMem_finset ({0, 1} : Finset (PrimeFieldClosure p))
    obtain ⟨c, hc⟩ := Infinite.exists_notMem_finset ({0, 1, a} : Finset (PrimeFieldClosure p))
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at ha hc
    refine ⟨a, c, Ne.symm hc.2.2, ha.1, ha.2, hc.1, hc.2.1, ?_⟩
    rw [hMapFiltPreservesPairing, fibre, fibre, gram_distinct_teichmuller fr hDataZ hαγ (Ne.symm hc.2.2), hXiImageEq, g₃]
    linarith
  obtain ⟨fin, dg, con⟩ := ThreePointModelBounds.model_degree_and_pairing_bounds X (fin_coord_infty_eq_basis_box X) hsum hgen
  have hMapFiltCompatibility := extended_degree_hom_le (b.φ ()) (b.size2 ()) (ThreePointModelBounds.saturated_of_lift_base X)
  refine ⟨(ThreePointModelBounds.saturated_of_lift_base X).hom (b.φ ()) (b.size2 () Unit), ne_top_of_le_ne_top fin hMapFiltCompatibility, ?_, ∅,
      Finset.disjoint_empty_left F,
    fun t _ t' ht' => ?_⟩
  · rw [mass_depthWeight_sub hαγ]
    exact (ENNReal.toReal_mono fin hMapFiltCompatibility).trans dg
  · have hf : ((ThreePointModelBounds.saturated_of_lift_base X).hom (b.φ ()) (b.size2 () Unit)).eval2 (t : OnePoint (PrimeFieldClosure p)) =
        ξ Z (rowShear α γ t' 1) (adjacentPairWeights α γ j) := by
      rw [LocalModels.ProjectiveFiltration.generic_fiber_hom, ThreePointModelBounds.model_generic_fiber_eq_star, ← mapFilt, fibre,
          value_eq_teichmuller_transvection fr hDataZ hαγ t', ht']
    refine ⟨hf, ?_⟩
    have key : norm2 (ThreePointModelBounds.saturated_of_lift_base X) ^ 2 ≤
        ((ThreePointModelBounds.saturated_of_lift_base X).hom (b.φ ()) (b.size2 () Unit)).localPairing t
            (((ThreePointModelBounds.saturated_of_lift_base X).hom (b.φ ()) (b.size2 () Unit)).eval2 t) := by
      rw [LocalModels.ProjectiveFiltration.generic_fiber_hom, LocalModels.ProjectiveFiltration.local_pairing_hom]
      exact con t
    rw [hf, hXiImageEq] at key
    exact key

end ArithmeticCore.NumberFields.AuxiliaryEstimates.SaturatedFiltration

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields.AuxiliaryEstimates.SaturatedFiltration
open AuxiliaryTheory AuxiliaryTheory.EffectiveMixedShimuraModelForm MetricCone ArithmeticCore.NumberFields

namespace RowGramBoundOfDepthReduction

variable {n : ℕ} {σ B : Type}

theorem tail_sum_eq_add_tail_sum_succ (a : Fin n → ℝ≥0) (i : Fin n) : level2 a i = a i + level2 a ((i : ℕ) + 1) := by
  have h : ∀ j : Fin n, (if (i : ℕ) ≤ j then a j else 0) =
      (if i = j then a j else 0) + if (i : ℕ) + 1 ≤ j then a j else 0 := by
    intro j
    by_cases hij : i = j
    · subst hij
      simp
    · have hNe : (i : ℕ) ≠ j := fun h => hij (Fin.ext h)
      by_cases hle : (i : ℕ) ≤ j
      · rw [ite_eq_left hle, ite_eq_right hij, ite_eq_left (by omega), zero_add]
      · rw [ite_eq_right hle, ite_eq_right hij, ite_eq_right (by omega), zero_add]
  simp only [level2, h, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

theorem eq_zero_of_le_index (a : Fin n → ℝ≥0) {l : ℕ} (h : n ≤ l) : level2 a l = 0 :=
  Finset.sum_eq_zero fun j _ => ite_eq_right (by omega)

def rowTailGap (top bot : B → σ) (a : σ × Fin n → ℝ≥0) (β : B) (l : ℕ) : ℝ≥0 :=
  level2 (fun j => a (top β, j)) l - level2 (fun j => a (bot β, j)) l

def weightedAdjacentPairSum [DecidableEq σ] [Fintype B] (top bot : B → σ) (a : σ × Fin n → ℝ≥0) : σ × Fin n → ℝ≥0 :=
  ∑ x : B × Fin n, rowTailGap top bot a x.1 x.2 • adjacentPairWeights (top x.1) (bot x.1) x.2

variable [DecidableEq σ] [Fintype B]

theorem depth_sum_top_eq_tail_gap (top bot : B → σ) (hinj : Function.Injective (Sum.elim top bot))
    (a : σ × Fin n → ℝ≥0) (β : B)
    (i : Fin n) : weightedAdjacentPairSum top bot a (top β, i) = rowTailGap top bot a β i := by
  simp only [weightedAdjacentPairSum, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [Finset.sum_eq_single (β, i)]
  · simp [adjacentPairWeights]
  · rintro ⟨β', j⟩ _ hNonzero
    simp only [adjacentPairWeights]
    rw [ite_eq_right, ite_eq_right, mul_zero]
    · rintro ⟨h, _⟩
      exact Sum.inl_ne_inr (@hinj (.inl β) (.inr β') h)
    · rintro ⟨h, hj⟩
      have hb : β = β' := Sum.inl_injective (@hinj (.inl β) (.inl β') h)
      exact hNonzero (by rw [← hb, ← hj])
  · intro h
    exact absurd (Finset.mem_univ _) h

theorem depth_sum_bot_eq_next_tail_gap (top bot : B → σ) (hinj : Function.Injective (Sum.elim top bot))
    (a : σ × Fin n → ℝ≥0) (β : B)
    (i : Fin n) : weightedAdjacentPairSum top bot a (bot β, i) = rowTailGap top bot a β ((i : ℕ) + 1) := by
  classical
  simp only [weightedAdjacentPairSum, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  have hProductEq : ∀ x : B × Fin n, rowTailGap top bot a x.1 x.2 * adjacentPairWeights (top x.1) (bot x.1) x.2
      (bot β, i) =
      if x.1 = β ∧ (i : ℕ) + 1 = x.2 then rowTailGap top bot a β ((i : ℕ) + 1) else 0 := by
    rintro ⟨β', j⟩
    simp only [adjacentPairWeights]
    rw [ite_eq_right (fun h => Sum.inl_ne_inr (@hinj (.inl β') (.inr β) h.1.symm))]
    by_cases h : β' = β ∧ (i : ℕ) + 1 = j
    · obtain ⟨rfl, hj⟩ := h
      simp [hj]
    · rw [ite_eq_right h, ite_eq_right, mul_zero]
      rintro ⟨hb, hj⟩
      exact h ⟨Sum.inr_injective (@hinj (.inr β') (.inr β) hb.symm), hj⟩
  simp only [hProductEq]
  by_cases hn : (i : ℕ) + 1 < n
  · rw [Finset.sum_eq_single (β, ⟨(i : ℕ) + 1, hn⟩)]
    · simp
    · rintro ⟨β', j⟩ _ hNonzero
      rw [ite_eq_right]
      rintro ⟨rfl, hj⟩
      exact hNonzero (by rw [Prod.mk.injEq]; exact ⟨rfl, Fin.ext hj.symm⟩)
    · intro h
      exact absurd (Finset.mem_univ _) h
  · rw [Finset.sum_eq_zero, rowTailGap, eq_zero_of_le_index _ (by omega), eq_zero_of_le_index _ (by omega), tsub_zero]
    rintro ⟨β', j⟩ _
    rw [ite_eq_right]
    rintro ⟨_, hj⟩
    have := j.isLt
    omega

theorem depth_sum_eq_zero_off_pairs (top bot : B → σ) (a : σ × Fin n → ℝ≥0) (r : σ) (hr : ∀ β, r ≠ top β ∧ r ≠ bot β)
    (i : Fin n) : weightedAdjacentPairSum top bot a (r, i) = 0 := by
  simp only [weightedAdjacentPairSum, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  refine Finset.sum_eq_zero fun x _ => ?_
  simp only [adjacentPairWeights]
  rw [ite_eq_right (fun h => (hr x.1).1 h.1), ite_eq_right (fun h => (hr x.1).2 h.1), mul_zero]

theorem interlacing_tail_difference_decomposition {x y : Fin n → ℝ≥0} (hI : InterlacingTails x y) (i : Fin n) :
    level2 x i - level2 y i ≤ x i ∧ x i - (level2 x i - level2 y i) = level2 y i - level2 x ((i : ℕ) + 1) ∧
    level2 x ((i : ℕ) + 1) - level2 y ((i : ℕ) + 1) ≤ y i ∧
    y i - (level2 x ((i : ℕ) + 1) - level2 y ((i : ℕ) + 1)) = level2 y i - level2 x ((i : ℕ) + 1) := by
  obtain ⟨h1, -, h3⟩ := hI i
  obtain ⟨hBound, -, -⟩ := hI ((i : ℕ) + 1)
  have hx := tail_sum_eq_add_tail_sum_succ x i
  have hy := tail_sum_eq_add_tail_sum_succ y i
  have r1 : ((level2 x i - level2 y i : ℝ≥0) : ℝ) = level2 x i - level2 y i := NNReal.coe_sub h1
  have r2 : ((level2 x ((i : ℕ) + 1) - level2 y ((i : ℕ) + 1) : ℝ≥0) : ℝ) =
      level2 x ((i : ℕ) + 1) - level2 y ((i : ℕ) + 1) :=
    NNReal.coe_sub hBound
  have hCastDiff : ((level2 y i - level2 x ((i : ℕ) + 1) : ℝ≥0) : ℝ) = level2 y i - level2 x ((i : ℕ) + 1) :=
      NNReal.coe_sub h3
  have hx' : (level2 x i : ℝ) = x i + level2 x ((i : ℕ) + 1) := by rw [hx, NNReal.coe_add]
  have hy' : (level2 y i : ℝ) = y i + level2 y ((i : ℕ) + 1) := by rw [hy, NNReal.coe_add]
  have hCoeLe : (level2 x ((i : ℕ) + 1) : ℝ) ≤ level2 y i := NNReal.coe_le_coe.mpr h3
  have hCoeLeSucc : (level2 y ((i : ℕ) + 1) : ℝ) ≤ level2 x ((i : ℕ) + 1) := NNReal.coe_le_coe.mpr hBound
  have l1 : level2 x i - level2 y i ≤ x i := by
    rw [← NNReal.coe_le_coe, r1]; linarith
  have hDiffLe : level2 x ((i : ℕ) + 1) - level2 y ((i : ℕ) + 1) ≤ y i := by
    rw [← NNReal.coe_le_coe, r2]; linarith
  refine ⟨l1, ?_, hDiffLe, ?_⟩
  · apply NNReal.eq
    rw [NNReal.coe_sub l1, r1, hCastDiff]; linarith
  · apply NNReal.eq
    rw [NNReal.coe_sub hDiffLe, r2, hCastDiff]; linarith

theorem depth_sum_le_of_interlacing (top bot : B → σ) (hinj : Function.Injective (Sum.elim top bot))
    (a : σ × Fin n → ℝ≥0)
    (hI : ∀ β, InterlacingTails (fun i => a (top β, i)) fun i => a (bot β, i)) : weightedAdjacentPairSum top bot a ≤ a := by
  rintro ⟨r, i⟩
  by_cases h : ∃ β, r = top β ∨ r = bot β
  · obtain ⟨β, rfl | rfl⟩ := h
    · rw [depth_sum_top_eq_tail_gap top bot hinj]
      exact (interlacing_tail_difference_decomposition (hI β) i).1
    · rw [depth_sum_bot_eq_next_tail_gap top bot hinj]
      exact (interlacing_tail_difference_decomposition (hI β) i).2.2.1
  · push Not at h
    rw [depth_sum_eq_zero_off_pairs top bot a r h]
    simp

theorem remainder_eq_on_paired_rows (top bot : B → σ) (hinj : Function.Injective (Sum.elim top bot))
    (a : σ × Fin n → ℝ≥0)
    (hI : ∀ β, InterlacingTails (fun i => a (top β, i)) fun i => a (bot β, i)) (β : B) (i : Fin n) :
    (a - weightedAdjacentPairSum top bot a) (top β, i) = (a - weightedAdjacentPairSum top bot a) (bot β, i) := by
  rw [Pi.sub_apply, Pi.sub_apply, depth_sum_top_eq_tail_gap top bot hinj, depth_sum_bot_eq_next_tail_gap top bot hinj]
  exact (interlacing_tail_difference_decomposition (hI β) i).2.1.trans (interlacing_tail_difference_decomposition (hI β) i).2.2.2.symm

end RowGramBoundOfDepthReduction

open RowGramBoundOfDepthReduction

theorem row_gram_bound_of_depth_reduction : RowGramBoundOfDepthReduction := by
  intro hForm hPartition hMainApp hDeltaBound hOver hReductionInput hInput hAuxiliary hNLe p _ _ W n ζ ξ κ hn hp2 hExistsE hPeriodAux hTRpow hFBound hWAux
  refine hForm p W n ξ κ ζ hFBound (hPartition p W n ξ κ ζ hFBound ?_)
  intro A σ B _ _ _ _ _ Z w a top bot k N s hU hF hinj hI hN hs
  classical
  have hExistsC : ∀ x : B × Fin n, ∃ c, SaturatedRowWitness ξ κ Z w top bot N s a
      (rowTailGap top bot a x.1 x.2 • adjacentPairWeights (top x.1) (bot x.1) x.2) c := by
    rintro ⟨β, j⟩
    have hNonzero : top β ≠ bot β := fun h => Sum.inl_ne_inr (@hinj (.inl β) (.inr β) h)
    obtain ⟨c, hc⟩ := hInput hNLe p W n ζ ξ κ hn hp2 hExistsE hPeriodAux hTRpow hFBound
      (hReductionInput hNLe hAuxiliary p W n ζ ξ κ hn hp2 hExistsE hPeriodAux hTRpow hFBound hWAux) Z w (top β) (bot β) j
      (insert ((s.coeff 0 : PrimeCoordinates.PrimeFieldClosure p))
          (Finset.univ.image fun v => ((N v : ResidueClosureWittVectors p).coeff 0 : PrimeCoordinates.PrimeFieldClosure p)))
      hNonzero hU hF
    exact ⟨_, hOver p W n ξ κ ζ hFBound Z w top bot k N s a β j _ c hU hF hinj hI hc⟩
  choose c hc using hExistsC
  have hsum : ∀ S : Finset (B × Fin n), ∃ d, SaturatedRowWitness ξ κ Z w top bot N s a
      (∑ x ∈ S, rowTailGap top bot a x.1 x.2 • adjacentPairWeights (top x.1) (bot x.1) x.2 +
          (a - weightedAdjacentPairSum top bot a)) d := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      rw [Finset.sum_empty, zero_add]
      exact ⟨_, hDeltaBound p W n ξ κ ζ hFBound Z w top bot k N s a _ hU hF hinj
          (remainder_eq_on_paired_rows top bot hinj a hI)⟩
    | insert x S hx ih =>
      obtain ⟨d, hd⟩ := ih
      rw [Finset.sum_insert hx, add_assoc]
      exact ⟨_, hMainApp p W n ξ κ ζ hFBound Z w top bot k N s a _ _ _ _ hU hF hinj hN (hc x) hd⟩
  obtain ⟨d, hd⟩ := hsum Finset.univ
  rw [← weightedAdjacentPairSum, add_tsub_cancel_of_le (depth_sum_le_of_interlacing top bot hinj a hI)] at hd
  exact ⟨d, hd⟩

end ArithmeticCore.NumberFields.AuxiliaryEstimates.SaturatedFiltration

end

end

section

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields.AuxiliaryEstimates.SaturatedFiltration
open AuxiliaryTheory AuxiliaryTheory.EffectiveMixedShimuraModelForm MetricCone ArithmeticCore.NumberFields

namespace TwoRowInterpolationGramLowerBound

variable {p : ℕ} [Fact p.Prime] [NeZero p]

omit [NeZero p] in
theorem isFrame_shear {A : Type} (t : ResidueClosureWittVectors p) {w : Matrix Bool A (ResidueClosureWittVectors p)} (hw : IsFrame2 w) :
    IsFrame2 (twoRowShear t w) := by
  unfold IsFrame2 at hw ⊢
  rw [Fintype.linearIndependent_iff] at hw ⊢
  intro g hg
  have row : ∀ α l, (twoRowShear t w α l).coeff 0 =
      (w α l).coeff 0 + if α = false then t.coeff 0 * (w true l).coeff 0 else 0 := by
    intro α l
    cases α <;> simp [twoRowShear, inverseBasisMatrix, WittVector.add_coeff_zero, WittVector.mul_coeff_zero]
  have hEval := hw (fun α => if α then g true + g false * t.coeff 0 else g false) (by
    rw [Fintype.sum_bool] at hg ⊢
    funext l
    have hl := congrFun hg l
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, row] at hl ⊢
    simp only [Bool.true_eq_false, Bool.false_eq_true, ↓reduceIte, add_zero] at hl ⊢
    linear_combination hl)
  intro α
  have h0 := hEval false
  have h1 := hEval true
  cases α
  · simpa using h0
  · simp only [↓reduceIte] at h1
    simp only [Bool.false_eq_true, ↓reduceIte] at h0
    rw [h0, zero_mul, add_zero] at h1
    exact h1

theorem adjacent_false_tail {n : ℕ} (j : Fin n) (l : ℕ) :
    level2 (fun i => adjacentLevelWeights j (false, i)) l = if l ≤ (j : ℕ) then 1 else 0 := by
  unfold level2 adjacentLevelWeights
  simp only [Bool.false_eq_true, ↓reduceIte]
  rw [Finset.sum_eq_single j (fun i _ hi => by simp [hi]) (by simp)]
  simp

theorem adjacent_true_tail {n : ℕ} (j : Fin n) (l : ℕ) :
    level2 (fun i => adjacentLevelWeights j (true, i)) l = if l + 1 ≤ (j : ℕ) then 1 else 0 := by
  unfold level2 adjacentLevelWeights
  simp only [↓reduceIte]
  rcases Nat.eq_zero_or_pos (j : ℕ) with hj | hj
  · rw [Finset.sum_eq_zero (fun i _ => by simp [hj])]
    simp [hj]
  · let i₀ : Fin n := ⟨(j : ℕ) - 1, by omega⟩
    rw [Finset.sum_eq_single i₀ (fun i _ hi => ?_) (by simp)]
    · simp only [show (i₀ : ℕ) = (j : ℕ) - 1 from rfl]
      split_ifs <;> first | rfl | omega
    · have hNonzero : (i : ℕ) + 1 ≠ j := fun h => hi (Fin.ext (by simp only [i₀]; omega))
      simp [hNonzero]

theorem adjacent_tails_interlace {n : ℕ} (j : Fin n) :
    InterlacingTails (fun i => adjacentLevelWeights j (false, i)) fun i => adjacentLevelWeights j (true, i) := by
  intro l
  rw [adjacent_false_tail, adjacent_false_tail, adjacent_true_tail]
  refine ⟨?_, ?_, ?_⟩ <;> split_ifs <;> first | omega | simp

theorem adjacent_mass_sub_eq_kappa {n : ℕ} (j : Fin n) (κ : ℝ) :
    EffectiveMixedShimuraModelForm.mass2 n κ (fun i => adjacentLevelWeights j (false, i)) - EffectiveMixedShimuraModelForm.mass2 n κ
        (fun i => adjacentLevelWeights j (true, i)) = κ := by
  have hX : EffectiveMixedShimuraModelForm.mass2 n κ (fun i => adjacentLevelWeights j (false, i)) = ((j : ℕ) + 1) * κ := by
    unfold EffectiveMixedShimuraModelForm.mass2 adjacentLevelWeights
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [Finset.sum_eq_single j (fun i _ hi => by simp [hi]) (by simp)]
    simp
  have hY : EffectiveMixedShimuraModelForm.mass2 n κ (fun i => adjacentLevelWeights j (true, i)) = (j : ℕ) * κ := by
    unfold EffectiveMixedShimuraModelForm.mass2 adjacentLevelWeights
    simp only [↓reduceIte]
    rcases Nat.eq_zero_or_pos (j : ℕ) with hj | hj
    · rw [Finset.sum_eq_zero (fun i _ => by simp [hj])]
      simp [hj]
    · let i₀ : Fin n := ⟨(j : ℕ) - 1, by omega⟩
      rw [Finset.sum_eq_single i₀ (fun i _ hi => ?_) (by simp)]
      · have e : (i₀ : ℕ) + 1 = j := by simp only [i₀]; omega
        simp only [e, ↓reduceIte, NNReal.coe_one, one_mul]
        rw [← e]; push_cast; ring
      · have hNonzero : (i : ℕ) + 1 ≠ j := fun h => hi (Fin.ext (by simp only [i₀]; omega))
        simp [hNonzero]
  rw [hX, hY]; ring

theorem adjacent_norm_eq_of_frames {W : PrimeCoordinates.ResidueClosureModel p} {n : ℕ} {ζ : PrimePowerCombination W n}
    {ξ : WittFrameCombination W n} {κ : ℝ}
    (hR : WittFrameCombinationLaws ζ ξ κ) {A : Type} [Fintype A] [DecidableEq A] (Z : A → SampleDomain → ZMod (p ^ n))
    {w w' : Matrix Bool A (ResidueClosureWittVectors p)} (j : Fin n) (hDataZ : Uniform2 (fun ω α => Z α ω)) (hw : IsFrame2 w)
    (hw' : IsFrame2 w') :
    norm2 (ξ Z w (adjacentLevelWeights j)) = norm2 (ξ Z w' (adjacentLevelWeights j)) := by
  have h := hR.gram Z w (adjacentLevelWeights j) (adjacentLevelWeights j) hDataZ hw
  have h' := hR.gram Z w' (adjacentLevelWeights j) (adjacentLevelWeights j) hDataZ hw'
  rw [MetricCone2.inner_self] at h h'
  rw [← h'] at h
  exact (pow_left_inj₀ (MetricCone2.normOf_nonneg _) (MetricCone2.normOf_nonneg _) two_ne_zero).1 h

theorem dist_smul_self_of_le_one {X : Type*} [MetricSpace X] [MetricCone X] {c : ℝ≥0} (hc : c ≤ 1) (x : X) :
    dist (c • x) x = (1 - c) * norm2 x := by
  have h := MetricCone.dist_scale c 1 x
  rw [one_smul] at h
  rw [h, MetricCone.norm2, NNReal.coe_one, abs_of_nonpos (by simpa using hc)]
  ring

end TwoRowInterpolationGramLowerBound

open TwoRowInterpolationGramLowerBound in
theorem adjacent_gram_bound_of_row_bound : TwoRowInterpolationGramLowerBound := by
  intro p _ _ W n ζ ξ κ hR hC A _ _ Z w j k N c s hDataZ hw hN hs hc
  have inj : Function.Injective (Sum.elim (fun _ : Unit => false) fun _ : Unit => true) := by
    rintro (⟨⟩ | ⟨⟩) (⟨⟩ | ⟨⟩) h <;> simp_all
  have law := hC Z w (adjacentLevelWeights j) (fun _ : Unit => false) (fun _ => true) k N
    (fun v => c v • ξ Z (twoRowShear (N v : ResidueClosureWittVectors p) w) (adjacentLevelWeights j)) s hDataZ hw inj
    (fun _ => adjacent_tails_interlace j) hN hs
  have hNormXiEq : ∀ t : ResidueClosureWittVectors p, norm2 (ξ Z (twoRowShear t w) (adjacentLevelWeights j)) =
      norm2 (ξ Z w (adjacentLevelWeights j)) :=
    fun t => adjacent_norm_eq_of_frames hR Z j hDataZ (isFrame_shear t hw) hw
  refine le_trans (le_of_eq ?_) law
  simp only [Fintype.sum_unique, adjacent_mass_sub_eq_kappa]
  change _ = ∑ v, norm2 (ξ Z w (adjacentLevelWeights j)) * (norm2 (ξ Z w (adjacentLevelWeights j)) -
    dist (c v • ξ Z (twoRowShear (N v : ResidueClosureWittVectors p) w) (adjacentLevelWeights j))
        (ξ Z (twoRowShear (N v : ResidueClosureWittVectors p) w) (adjacentLevelWeights j))) - κ
  simp only [dist_smul_self_of_le_one (hc _), hNormXiEq, Finset.sum_mul]
  congr 1
  refine Finset.sum_congr rfl fun v _ => ?_
  ring

end ArithmeticCore.NumberFields.AuxiliaryEstimates.SaturatedFiltration

end

end
