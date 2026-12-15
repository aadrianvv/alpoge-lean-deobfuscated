/- Reading edition
Derives monotonicity and shift identities for lifts on nondegenerate pairs, relates
invertible matrix changes to projective parameters, and establishes Gaussian moment
bounds.
-/

module

public import P.PrimeCoordinates.D.DegreeFiltrationsAndLiftClosure

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates
open MetricCone CompleteCATZeroSpace
variable {p : ℕ} [Fact p.Prime] {W : ResidueClosureModel p} {j : ℕ} {D : WeightedSupportSystem W} {η l : ℝ} {G : LevelFunction W j}

theorem Uniform2.digits_pair {n : ℕ} {L L' : SampleDomain → ZMod (p ^ n)} (h : Uniform2 (pair2 L L')) :
    Uniform2 fun ω (a : Fin 2 × Fin n) => (slotCompression p a.2 ∘ ![L, L'] a.1) ω := by
  have bij : Function.Bijective fun (x : Fin 2 → ZMod (p ^ n)) (a : Fin 2 × Fin n) => slotCompression p a.2 (x a.1) :=
    (Equiv.curry _ _ _).symm.bijective.comp (digits_bijective n).comp_left
  exact h.fin_two_of_pair.comp (uniform_fibers_equiv (Equiv.ofBijective _ bij))
theorem DegreeFiltration.linearCombination_fin_two {R : Type} [CommRing R] (a : Fin 2 → R) (E₁ E₂ : SampleDomain → R) :
    ratio_scalar_descends a ![E₁, E₂] = fun ω => a 0 * E₁ ω + a 1 * E₂ ω := by
  funext ω
  simp [ratio_scalar_descends]

namespace GrowthActionCompatibility
open SignedCoordinate DegreeFiltration
variable [W.IsDense] {O : GrowthActionCompatibility D η l G} (h : Orthogonal2 p η l) (hG : Good D η l j G)
  {ϱ secondWeight : ℝ≥0} {γ γ' : ℝ → ℝ≥0} {q q' : LevelFunction W (j + 1)}
include h hG
private theorem Lift.box_add_survives_and_graph_eq (hq : O.Lift ϱ γ q) (hq' : O.Lift secondWeight γ' q') (g : LinearGroup p j) :
    EventuallyMatchesGrowth G g (Finsupp.single 0 (ϱ : ℝ) + Finsupp.single 1 (secondWeight : ℝ)) (q (evenLinearForm (survives g 0)) ⊞₂ q' (evenLinearForm (survives g 1))) ∧
    O.inducedMap (q (evenLinearForm (survives g 0)) ⊞₂ q' (evenLinearForm (survives g 1))) =
      O.inducedMap (ϱ • G.up (j + 1) (evenLinearForm (survives g 0)) ⊞₂ secondWeight • G.up (j + 1) (evenLinearForm (survives g 1))) ⊞₂
        (O.Z.F γ (reduceCoeffs (survives g 0)) ⊞₂ O.Z.F γ' (reduceCoeffs (survives g 1))) := by
  have mem : ∀ (c : ℝ≥0) i, c • G.up (j + 1) (evenLinearForm (survives g i)) ∈ growthMatchingClosure G g := fun c i => ((up_matchesGrowth_single h hG g i).smul h hG c).mem_hom_iff_intertwines
  refine ⟨(hq.single_coordinate_condition h hG g 0).box h hG (hq'.single_coordinate_condition h hG g 1), ?_⟩
  rw [O.graphSubgroup_box h hG (hq.single_coordinate_condition h hG g 0).mem_hom_iff_intertwines (hq'.single_coordinate_condition h hG g 1).mem_hom_iff_intertwines, hq.map_eval_of_reduction_ne_zero h hG (reduce_basis_image_ne_zero g 0),
    hq'.map_eval_of_reduction_ne_zero h hG (reduce_basis_image_ne_zero g 1), O.graphSubgroup_box h hG (mem ϱ 0) (mem secondWeight 1), O.transfer_smul2, O.transfer_smul2,
    O.box_rearrange_generators h hG (O.transported_isOrtho h hG g hq.weight3 (reduce_basis_image_ne_zero g 0)) (O.transported_isOrtho h hG g hq'.weight3 (reduce_basis_image_ne_zero g 1))]
private theorem Lift.box_add_shear_eq_of_weight_invariance (hq : O.Lift ϱ γ q) (hq' : O.Lift secondWeight γ' q') (hGammaLe10 : ϱ ≤ secondWeight) (m : ℕ)
    (coordinateTransport : O.Z.F γ (Finsupp.single 0 1 + (m : ZMod p) • Finsupp.single 1 1) ⊞₂ O.Z.F γ' (Finsupp.single 1 1) =
      O.Z.F γ (Finsupp.single 0 1) ⊞₂ O.Z.F γ' (Finsupp.single 1 1)) {L L'} (hL : Uniform2 (pair2 L L')) :
    q (fun ω => L ω + m • L' ω) ⊞₂ q' L' = q L ⊞₂ q' L' := by
  have h₀ := nondegenerate_transformed_pair (1 : LinearGroup p j)
  obtain ⟨σ, rfl, rfl⟩ := h₀.conj_pair hL
  rw [← hq.symmetric2.eqv σ _ h₀.toPaired, ← hq'.symmetric2.eqv σ _ h₀.snd, ← smul_box2]
  refine (congrArg (· ⊞₂ _) (hq.symmetric2.eqv σ _ (h₀.pair_add_function_of_snd (m • ·)).toPaired).symm).trans
    ((smul_box2 _ _ _).symm.trans (congrArg (σ • ·) ?_))
  have hBasisSumImage : reduceCoeffs (basisVector 0 + (m : ZMod (p ^ (j + 1))) • basisVector 1 : LevelVector p j) =
      Finsupp.single 0 1 + (m : ZMod p) • Finsupp.single 1 1 := by
    rw [reduce_coeffs_add, reduce_coeffs_smul, reduce_coeffs_basis, reduce_coeffs_basis, slot_compression_zero_eq_cast_hom, map_natCast]
  obtain ⟨g, g₀, g₁⟩ := exists_map_basis_pair (a := basisVector 0 + (m : ZMod (p ^ (j + 1))) • basisVector 1) (b := (basisVector 1 : LevelVector p j))
    (by rw [hBasisSumImage, reduce_coeffs_basis]; exact linearIndependent_shear_pair _)
  have hCoordZero2 : evenLinearForm (survives g 0) = fun ω => evenLinearForm (survives 1 0) ω + m • evenLinearForm (survives 1 1) ω := by
    simp only [g₀, evenLinearForm, linear_form_add, linear_form_smul, nsmul_eq_mul]
    rfl
  have hCoordOne : evenLinearForm (survives g 1) = evenLinearForm (survives 1 1) := congrArg evenLinearForm g₁
  have flat : ∀ {x : LevelFunction W (j + 1)}, Eqv x → Le x x →
      ϱ • x (evenLinearForm (survives g 0)) ⊞₂ secondWeight • x (evenLinearForm (survives g 1)) = ϱ • x (evenLinearForm (survives 1 0)) ⊞₂ secondWeight • x (evenLinearForm (survives 1 1)) := fun hx le => by
    rw [hCoordZero2, hCoordOne]
    exact (le.smul_mono3 hGammaLe10).shift_nsmul (hx.smul ϱ) (hx.smul secondWeight) m h₀
  obtain ⟨single_coordinate_condition, inducedMap⟩ := hq.box_add_survives_and_graph_eq h hG hq' g
  obtain ⟨hHeightPos, hHeightBound8⟩ := hq.box_add_survives_and_graph_eq h hG hq' 1
  have up := hG.up_properties h j.le_succ
  rw [flat up.1.eqv up.2.1, g₀, g₁, hBasisSumImage, reduce_coeffs_basis, coordinateTransport, ← reduce_coeffs_basis (j := j), ← reduce_coeffs_basis (j := j), ← g₀] at inducedMap
  rw [← hCoordZero2]
  rw [g₁] at single_coordinate_condition
  exact O.graphSubgroup_injective h hG (single_coordinate_condition.congr h hG (by rw [weighted_boxSum_two_nonneg, weighted_boxSum_two_nonneg, flat partitionElement_equivariant partition_element_le_self])).mem_hom_iff_intertwines hHeightPos.mem_hom_iff_intertwines
    (inducedMap.trans hHeightBound8.symm)
theorem Lift.mono (hq : O.Lift ϱ γ q) (hq' : O.Lift secondWeight γ' q') (hGammaLe10 : ϱ ≤ secondWeight)
    (hγ : ∀ μ ∈ Set.Ico (1 : ℝ) p, γ μ ≤ γ' μ) : Le q q' := fun _ _ hE => by
  simpa using hq.box_add_shear_eq_of_weight_invariance h hG hq' hGammaLe10 1 (by simpa using O.Z.F_box_eq_of_le hq.weight3 hq'.weight3 hγ) hE
theorem lift_smul_up_zero (O : GrowthActionCompatibility D η l G) (ϱ : ℝ≥0) : O.Lift ϱ 0 fun E => ϱ • G.up (j + 1) E := by
  simpa using (O.lift_up_zero h hG).smul h hG ϱ
theorem Lift.shift (hq : O.Lift ϱ γ q) (hGammaLe10 : ϱ ≤ secondWeight) {L L'} (hL : Uniform2 (pair2 L L')) :
    q (fun ω => L ω + p * L' ω) ⊞₂ secondWeight • G.up (j + 1) L' = q L ⊞₂ secondWeight • G.up (j + 1) L' := by
  simpa using hq.box_add_shear_eq_of_weight_invariance h hG (O.lift_smul_up_zero h hG secondWeight) hGammaLe10 p (by simp) hL
private theorem Lift.box_invariant_upper_right_mod_zero (hq : O.Lift ϱ γ q) {E₁ E₂} (hE : Uniform2 (pair2 E₁ E₂))
    (g : Matrix (Fin 2) (Fin 2) (ZMod (p ^ (j + 1)))) (hg : IsUnit g) (hs : slotCompression p 0 (g 0 1) = 0) :
    q (ratio_scalar_descends (g 0) ![E₁, E₂]) ⊞₂ ϱ • G.up (j + 1) (ratio_scalar_descends (g 1) ![E₁, E₂]) = q E₁ ⊞₂ ϱ • G.up (j + 1) E₂ := by
  have hy := O.lift_smul_up_zero h hG ϱ
  have le : Le (fun E => ϱ • G.up (j + 1) E) q := hy.mono h hG hq le_rfl fun _ _ => zero_le
  have smul : ∀ (c : ZMod (p ^ (j + 1))) a, ratio_scalar_descends (c • a) ![E₁, E₂] = fun ω => c * ratio_scalar_descends a ![E₁, E₂] ω := fun c a => by
    simp [linearCombination_fin_two, mul_add, mul_assoc]
  have add : ∀ a b, ratio_scalar_descends (a + b) ![E₁, E₂] = fun ω => ratio_scalar_descends a ![E₁, E₂] ω + ratio_scalar_descends b ![E₁, E₂] ω := fun a b => by
    funext ω
    simp only [linearCombination_fin_two, Pi.add_apply]
    ring
  refine (matrix_induction_of_block_zero_mod_p {0} (fun g => Uniform2 (pair2 (ratio_scalar_descends (g 0) ![E₁, E₂]) (ratio_scalar_descends (g 1) ![E₁, E₂])) ∧
    q (ratio_scalar_descends (g 0) ![E₁, E₂]) ⊞₂ ϱ • G.up (j + 1) (ratio_scalar_descends (g 1) ![E₁, E₂]) = q E₁ ⊞₂ ϱ • G.up (j + 1) E₂)
    ?_ ?_ ?_ ?_ g hg (by simpa [Fin.forall_fin_two] using hs)).2
  · simpa [linearCombination_fin_two] using hE
  · simp only [Fin.forall_fin_two, Matrix.updateRow_self, Matrix.updateRow_ne zero_ne_one,
      Matrix.updateRow_ne one_ne_zero, smul]
    refine fun g => ⟨fun β ⟨u, e⟩ => ⟨u.shearMatrix fun _ => β.mulLeft, ?_⟩,
      fun β ⟨u, e⟩ => ⟨(u.swap.shearMatrix fun _ => β.mulLeft).swap, ?_⟩⟩
    · rw [hq.scaleParameter h hG β u.toPaired, e]
    · rw [← e]
      exact congrArg _ (hy.scaleParameter h hG β u.snd)
  · rintro g l l' ne mem ⟨u, e⟩
    obtain ⟨rfl, rfl⟩ : l = 1 ∧ l' = 0 := by revert l l'; decide
    rw [Matrix.updateRow_self, Matrix.updateRow_ne zero_ne_one, add]
    refine ⟨(u.swap.pair_add_function_of_snd id).swap, ?_⟩
    rw [← e, box_comm, box_comm (q _)]
    exact le _ _ u.swap
  · rintro g l l' ne ⟨u, e⟩
    obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ : l = 0 ∧ l' = 1 ∨ l = 1 ∧ l' = 0 := by revert l l'; decide
    · rw [Matrix.updateRow_self, Matrix.updateRow_ne one_ne_zero, add, smul]
      exact ⟨u.pair_add_function_of_snd (p * ·), (hq.shift h hG le_rfl u).trans e⟩
    · rw [Matrix.updateRow_self, Matrix.updateRow_ne zero_ne_one, add, smul]
      refine ⟨(u.swap.pair_add_function_of_snd (p * ·)).swap, ?_⟩
      rw [← e, box_comm, box_comm (q _)]
      simpa using le.shift_nsmul hy.symmetric2.eqv hq.symmetric2.eqv p u.swap
theorem Lift.box_add_rows_eq_of_projective_direction (hq : O.Lift ϱ γ q) {E₁ E₂} (hE : Uniform2 (pair2 E₁ E₂))
    (g : Matrix (Fin 2) (Fin 2) (ZMod (p ^ (j + 1)))) (hg : IsUnit g) (s : OnePoint (ZMod p))
    (hs : match s with
      | OnePoint.infty => slotCompression p 0 (g 0 0) = 0
      | (s : ZMod p) => slotCompression p 0 (g 0 1) = s * slotCompression p 0 (g 0 0)) :
    q (ratio_scalar_descends (g 0) ![E₁, E₂]) ⊞₂ ϱ • G.up (j + 1) (ratio_scalar_descends (g 1) ![E₁, E₂]) =
      component2 q (fun E => ϱ • G.up (j + 1) E) E₁ E₂ s := by
  suffices key : ∃ g' : Matrix (Fin 2) (Fin 2) (ZMod (p ^ (j + 1))), IsUnit g'.det ∧ slotCompression p 0 (g' 0 1) = 0 ∧
      ∀ i, ratio_scalar_descends (g i) ![E₁, E₂] = ratio_scalar_descends (g' i) ![projectiveForm E₁ E₂ s, projectiveCompanion E₁ E₂ s] by
    obtain ⟨g', unit, line, e⟩ := key
    rw [e, e]
    exact hq.box_invariant_upper_right_mod_zero h hG (nondegenerate_shear hE s).1 g' ((Matrix.isUnit_iff_isUnit_det _).2 unit) line
  rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_fin_two] at hg
  induction s using OnePoint.rec with
  | infty =>
    refine ⟨Matrix.of fun i => ![g i 1, g i 0], ?_, hs, fun i => ?_⟩
    · convert hg.neg using 1
      simp [Matrix.det_fin_two]
    · simp [linearCombination_fin_two, projectiveForm, projectiveCompanion, add_comm]
  | coe s =>
    refine ⟨Matrix.of fun i => ![g i 0, g i 1 - s.val * g i 0], ?_, ?_, fun i => ?_⟩
    · convert hg using 1
      simp [Matrix.det_fin_two]
      ring
    · change slotCompression p 0 (g 0 1 - (s.val : ZMod (p ^ (j + 1))) * g 0 0) = 0
      simp only [slot_compression_zero_eq_cast_hom] at hs ⊢
      rw [map_sub, map_mul, map_natCast, ZMod.natCast_zmod_val, hs, sub_self]
    · funext ω
      simp [linearCombination_fin_two, projectiveForm, projectiveCompanion]
      ring
set_option linter.unusedSectionVars false in
theorem Lift.gaussian_moments_and_box (hq : O.Lift ϱ γ q) (hq' : O.Lift secondWeight γ' q') {L L'} (hL : Uniform2 (pair2 L L')) :
    HasGaussianMoments (q L) ∧ HasGaussianMoments (q L ⊞₂ q' L') := by
  have hp : 3 ≤ p := by have := h.hScaledBound8; omega
  refine ⟨(ControlledApprox.slotCompression hL.toPaired hp (transition_weights_admissible hq.weight3) (hq.controlled_approx_of_same_point L hL.toPaired)).2, ?_⟩
  have one : ∀ α, ratio_scalar_descends ((1 : Matrix (Fin 2) (Fin 2) (ZMod (p ^ (j + 1)))) α) ![L, L'] = ![L, L'] α := by
    simp [Fin.forall_fin_two, linearCombination_fin_two]
  have digit : ∀ α i, digitLinearCombination i ((1 : Matrix (Fin 2) (Fin 2) (ZMod (p ^ (j + 1)))) α) ![L, L'] =
      slotCompression p i ∘ ![L, L'] α := by
    simp [Fin.forall_fin_two, digitLinearCombination, ratio_scalar_descends, slot_compression_zero_eq_cast_hom, funext_iff]
  set c : Fin 2 → ℕ → ℝ → ℝ≥0 := ![transitionWeights η l j ϱ γ, transitionWeights η l j secondWeight γ']
  have weight3 : ∀ α i, isAdmissibleWeight p (c α i) := Fin.forall_fin_two.2 ⟨transition_weights_admissible hq.weight3, transition_weights_admissible hq'.weight3⟩
  have controlled_approx_of_same_point := chart2 (D := D) hL.fin_two_of_pair 1 isUnit_one c weight3 ![q L, q' L']
    (by simpa only [one] using Fin.forall_fin_two.2 ⟨hq.symmetric2.eqv.perm_apply_eq_of_fixes_torsion hL.toPaired, hq'.symmetric2.eqv.perm_apply_eq_of_fixes_torsion hL.snd⟩)
    (by simpa only [one] using Fin.forall_fin_two.2 ⟨hq.controlled_approx_of_same_point L hL.toPaired, hq'.controlled_approx_of_same_point L' hL.snd⟩) hp
  obtain ⟨𝒦, flat, mem, -⟩ := D.flat hL.digits_pair
  have tail := D.gaussian_moments_and_box hp hL.digits_pair (fun a => c a.1 a.2) fun a => weight3 a.1 a.2
  rw [flat.finsetBoxSum_prod fun a => mem _ a (weight3 _ _)] at tail
  rw [boxSum_eq_box_of_support_pair zero_ne_one (u := ![q L, q' L']) (by decide) (by simp)] at controlled_approx_of_same_point
  simp only [digit, fun α => flat.finsetBoxSum_range (w := fun i => D.fibre_interp_indicator_eq_box_add (c α i) (slotCompression p i ∘ ![L, L'] α))
    fun i hi => mem _ (α, ⟨i, hi⟩) (weight3 α i)] at controlled_approx_of_same_point
  obtain ⟨law, norm, -⟩ := controlled_approx_of_same_point.extendedGroupLaw
  change HasGaussianMoments (![q L, q' L'] 0 ⊞₂ ![q L, q' L'] 1)
  rw [HasGaussianMoments, law, norm]
  exact tail
end GrowthActionCompatibility

end AuxiliaryTheory.PrimeCoordinates
