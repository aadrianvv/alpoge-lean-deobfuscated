/- Reading edition
Bounds the dimension of the kernel of a high power of coordinate operators within the
low-degree part by an ε² multiple, combining per-coordinate estimates through the measure
of a bounded strip.
-/

module

public import P.CoordinateModels.A.AffineWeightedSystemMassBounds
import P.Auxiliary.E.EndomorphismImagesOfSubobjects
import P.Auxiliary.V.ValuedLatticeDistanceBasics

@[expose] public section

open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.CoordinateModels.AuxiliaryEstimate
open FiniteRankModel SubmoduleModel

private theorem val_inf_le_val_inf_add {L : Type*} [CompleteValuedLattice L] {V V' Y T E Z : L} (hV : IsCompl V V')
    (hY : Y = Y ⊓ V ⊔ Y ⊓ V') (hE : E ≤ V) (hDataZ : Z ≤ Y ⊔ V' ⊔ T) :
    val (E ⊓ Z) ≤ val (E ⊓ Y) + val T := by
  have hInfSupLeY : V ⊓ (Y ⊔ V') ≤ Y :=
    (inf_le_inf_left V (sup_le (hY.le.trans (sup_le_sup_left inf_le_right _))
      le_sup_right)).trans (by
      rw [inf_comm, sup_inf_assoc_of_le _ inf_le_right, inf_comm V', hV.inf_eq_bot, sup_bot_eq]
      exact inf_le_left)
  have e₁ := ValuedLattice.val_sup_add_val_inf2 (E ⊓ (Y ⊔ V' ⊔ T)) (Y ⊔ V')
  rw [inf_assoc, inf_eq_right.2 (le_sup_left : Y ⊔ V' ≤ Y ⊔ V' ⊔ T)] at e₁
  linarith [ValuedLattice.val_sup_add_val_inf2 (Y ⊔ V') T, CompleteValuedLattice.val_nonneg ((Y ⊔ V') ⊓ T),
    ValuedLattice.val_mono (inf_le_inf_left E hDataZ),
    ValuedLattice.val_mono (le_inf inf_le_left ((inf_le_inf_right _ hE).trans hInfSupLeY) : E ⊓ (Y ⊔ V') ≤ E ⊓ Y),
    ValuedLattice.val_mono (sup_le inf_le_right le_sup_left : E ⊓ (Y ⊔ V' ⊔ T) ⊔ (Y ⊔ V') ≤ Y ⊔ V' ⊔ T)]
section DimensionTheory3
variable {K : Type} [Field K] {M : FiniteRankModel.{0} K}

private theorem dim_aeval_of_nilpotent_on_sub {g : M.toSubmoduleModel.endomorphismAlgebra} {f : Polynomial K} (hf : f.coeff 0 = 1)
    {n : ℕ} {A : M.Sub Unit} (hA : A ≤ Sub.comapEnd (g ^ n) ⊥) :
    size2 (A.mapEnd (Polynomial.aeval g f) : M.Sub Unit) = size2 A := by
  obtain ⟨Q, H, hp⟩ := ((Polynomial.irreducible_X (R := K)).coprime_iff_not_dvd.2
    (by rw [Polynomial.X_dvd_iff, hf]; exact one_ne_zero)).pow_left (m := n)
  have e := congrArg (Polynomial.aeval g) hp
  simp only [map_add, map_mul, map_one, Polynomial.aeval_X_pow] at e
  refine le_antisymm (FiniteRankModel.dim_endoMap_le _ _)
    ((dim_mono ?_).trans (FiniteRankModel.dim_endoMap_le (Polynomial.aeval g H) _))
  rw [← Sub.mapEnd_mul]
  nth_rw 1 [← Sub.mapEnd_one A, ← e]
  refine (Sub.mapEnd_add_le _ _ A).trans (sup_le ?_ le_rfl)
  rw [Sub.mapEnd_mul]
  exact ((Sub.map_end_mono _ ((Sub.gc_mapEnd_comapEnd _).l_le hA)).trans (Sub.endoMap_bot _).le).trans bot_le
private theorem aeval_image_le_of_pow_image_le {g : M.toSubmoduleModel.endomorphismAlgebra} (f : Polynomial K) {n : ℕ} {A B : M.Sub Unit}
    (hA : A ≤ Sub.comapEnd (g ^ n) ⊥) (h : ∀ i ≤ n, A.mapEnd (g ^ i) ≤ B) :
    A.mapEnd (Polynomial.aeval g f) ≤ B := by
  rw [Polynomial.aeval_eq_sum_range]
  refine Sub.endoMap_sum_le fun i _ => (Sub.endoMap_smul_le _ _ _).trans ?_
  rcases le_or_gt i n with hi | hi
  · exact h i hi
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hi.le
  rw [add_comm, pow_add, Sub.mapEnd_mul]
  exact (Sub.map_end_mono _ ((Sub.gc_mapEnd_comapEnd _).l_le hA)).trans ((Sub.endoMap_bot _).trans_le bot_le)
end DimensionTheory3

variable {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ}

namespace AffineWeightedSystem
variable (S : AffineWeightedSystem dep)

private theorem ceil_N_lt_add_one : (S.sizeCeiling : ℝ) < S.P.N + 1 := by
  exact Nat.ceil_lt_add_one S.N_pos.le
private theorem eight_le_N : 8 ≤ S.P.N := by
  have := S.eight_le_delta
  rw [S.ok.delta_eq_eps_mul_N] at this
  nlinarith [S.ok.scaled_card_mul_epsilon_le_one, S.N_pos,
    (Nat.cast_nonneg _ : (0 : ℝ) ≤ Fintype.card (WittPolynomials.CoordIndex dep))]
private theorem measurableSet_region_y_le (c : ℝ) :
    MeasurableSet (S.P.boundedStrip ∩ {ω | ∀ β' : WittPolynomials.CoordIndex dep, S.P.y ω β' ≤ c}) := by
  refine S.P.measurableSet_truncated_strip.inter ?_
  rw [Set.ofPred_forall]
  exact .iInter fun β =>
    measurableSet_le ((measurable_pi_apply β).comp S.P.measurable_y) measurable_const
private theorem second_nonneg_lt_y {ω : logT (WittPolynomials.CoordIndex dep)} (h : ω ∈ S.P.boundedStrip)
    (β : WittPolynomials.CoordIndex dep) : 0 ≤ (ω β).2 ∧ (ω β).2 < S.P.y ω β := by
  have := (h.1 β).2
  unfold lowerUnit at this
  exact ⟨(h.2 β).1, by unfold Orthogonal2.y; linarith⟩
private theorem dim_cell_inf_shift_le (β : WittPolynomials.CoordIndex dep) :
    size2 (S.X.C.cell (S.P.boundedStrip ∩ {ω | ∀ β', S.P.y ω β' ≤ 2 * S.sizeCeiling + 2}) ⊓
      S.X.Y (Pi.single β (S.p ^ β.1.2)) (Pi.single β 1) 0 (S.P.A + S.P.Δ - 5 - S.sizeCeiling)) ≤
      2 * (S.P.ε ^ 2 * (S.P.r * S.P.Δ ^ Fintype.card (WittPolynomials.CoordIndex dep))) := by
  have hN := S.eight_le_N
  have hn := S.ceil_N_lt_add_one
  refine (S.X.meet β _ (S.P.A + S.P.Δ - 2 * S.sizeCeiling - 2) _ S.P.s (S.measurableSet_region_y_le _) S.ok.hSNonneg
    fun ω h => ?_).trans ?_
  · obtain ⟨hR, hy⟩ := h
    have hx := S.second_nonneg_lt_y hR β
    have hk : (1 : ℝ) ≤ coordLevel dep β + 1 := le_add_of_nonneg_left (Nat.cast_nonneg _)
    have e : (coordLevel dep β * (ω β).1 + (ω β).2 : ℝ) / (coordLevel dep β + 1) +
        (S.P.A + S.P.Δ) / (coordLevel dep β + 1) = (ω β).1 + ((ω β).2 + S.P.y ω β) / (coordLevel dep β + 1) := by
      unfold Orthogonal2.y
      field_simp
      ring
    have := div_le_self (a := (ω β).2 + S.P.y ω β) (by linarith) hk
    have hYDef : S.P.y ω β = S.P.A + S.P.Δ - (ω β).1 := rfl
    exact ⟨by linarith [hy β], by linarith [hy β, S.ok.importedHeightGapProof β]⟩
  have hf := (abs_le.1 (S.ok.hBoxMeasLo (Set.Icc 0 fun _ => 3 * S.P.N) measurableSet_Icc fun x hx β =>
    ⟨hx.1 β, (hx.2 β).trans (by linarith : 3 * S.P.N ≤ 4 * S.P.N)⟩)).2
  rw [measureReal_def (μ := volume), Real.volume_Icc_pi_toReal fun _ => by simp; linarith] at hf
  simp only [Pi.zero_apply, sub_zero, Finset.prod_const, Finset.card_univ] at hf
  rw [S.X.law]
  refine (mul_le_mul_of_nonneg_left
    (measureReal_mono (s₂ := S.P.secondCoordSlice (Set.Icc 0 fun _ => 3 * S.P.N)) fun ω h =>
      ⟨h.1.1, fun β => (S.second_nonneg_lt_y h.1 β).1, fun β => show (ω β).2 ≤ 3 * S.P.N by
        linarith [(S.second_nonneg_lt_y h.1 β).2, h.2 β]⟩) (Real.exp_pos _).le).trans ?_
  have hε : 10 * (Fintype.card (WittPolynomials.CoordIndex dep) : ℝ) * S.P.ε ≤ 1 := by
    nlinarith [S.ok.scaled_card_mul_epsilon_le_one, S.ok.ε_pos]
  nlinarith [mul_le_mul_of_nonneg_right hε (mul_nonneg S.ok.r_pos.le (pow_nonneg (by linarith) _ :
    0 ≤ (3 * S.P.N) ^ Fintype.card (WittPolynomials.CoordIndex dep))), S.ok.r_pos, S.ok.small,
    Real.exp_pos (-S.P.s ^ 2 / (4 * S.κ))]
theorem dim_lift_cell_inf_lift_le (β : WittPolynomials.CoordIndex dep) :
    size2 (S.m.lift (S.X.C.cell (S.P.boundedStrip ∩ {ω | ∀ β', S.P.y ω β' ≤ 2 * S.sizeCeiling + 2})) ⊓
      S.m.lift (S.X.Y (Pi.single β (S.p ^ β.1.2)) (Pi.single β 1) 0 (S.P.A + S.P.Δ - 5 - S.sizeCeiling))) ≤
      5 * S.P.ε ^ 2 * (S.P.r * S.P.Δ ^ Fintype.card (WittPolynomials.CoordIndex dep)) := by
  have hE := S.measurableSet_region_y_le (2 * S.sizeCeiling + 2)
  have hT : MeasurableSet {ω : logT (WittPolynomials.CoordIndex dep) | ∃ β', S.P.R ≤ (ω β').2} := by
    rw [Set.ofPred_exists]
    exact .iUnion fun β' => measurableSet_le measurable_const (by fun_prop)
  have hG : MeasurableSet
      (Set.univ.pi fun _ : WittPolynomials.CoordIndex dep => Set.Ico S.P.A (S.P.A + S.P.Δ)) :=
    .univ_pi fun _ => measurableSet_Ico
  have hV := measurable_coordSum hG
  have hD := (S.P.measurableSet_lower_region (B := WittPolynomials.CoordIndex dep)).diff S.P.measurableSet_truncated_strip
  have hCellLeM : S.X.C.cell _ ≤ S.X.M S.P := S.X.C.cell_mono_ae hE S.P.measurableSet_lower_region
    (HasSubset.Subset.eventuallyLE fun ω h β' => ⟨(h.1.1 β').1, (h.1.2 β').1⟩)
  have hK : S.X.baseKernel S.P ≤ S.X.M S.P :=
    S.X.C.cell_mono_ae hD S.P.measurableSet_lower_region Set.sdiff_subset.eventuallyLE
  rw [← S.m.liftEq (S.X.C.cell _), inf_eq_left.2 hCellLeM, ← S.m.liftEq (S.X.Y _ _ _ _),
    ← S.m.lift_inf _ _ le_sup_right]
  refine (S.m.upperBound5 _).trans ?_
  rw [inf_eq_left.2 (inf_le_left.trans (sup_le hCellLeM hK)),
    inf_eq_right.2 (le_inf le_sup_right le_sup_right), sup_comm (S.X.C.cell _),
    sup_inf_assoc_of_le _ le_sup_right, sub_add_eq_add_sub, sub_le_iff_le_add]
  refine (add_le_add ((dim_sup_le_add _ _).trans (add_le_add le_rfl ((val_inf_le_val_inf_add
    (S.X.C.cell_isCompl hV) (S.X.shifted_step_split_sum_cell β _ _ hG)
    (S.X.C.cell_mono_ae hE hV (HasSubset.Subset.eventuallyLE fun ω h β' _ => h.1.1 β'))
    (sup_le (inf_le_left.trans (le_sup_left.trans le_sup_left))
      ((S.X.C.cell_mono_ae hD (hV.compl.union hT) (HasSubset.Subset.eventuallyLE fun ω ⟨hM, hg⟩ =>
        (em _).elim Or.inr fun hR => Or.inl fun hAllBeta => hg ⟨fun β' => hAllBeta β' (Set.mem_univ _),
          fun β' => ⟨(hM β').2, not_le.1 fun h => hR ⟨β', h⟩⟩⟩)).trans
      ((S.X.C.cellUnion _ _ hV.compl hT).trans_le
        (sup_le (le_sup_right.trans le_sup_left) le_sup_right))))).trans
    (add_le_add (S.dim_cell_inf_shift_le β)
      ((S.X.C.valCell _ hT).trans_le (S.X.law ▸ S.ok.tail)))))) le_rfl).trans ?_
  linarith [mul_nonneg (sq_nonneg S.P.ε) (mul_pos S.ok.r_pos
    (pow_pos (by linarith [S.eight_le_delta] : (0 : ℝ) < S.P.Δ) (Fintype.card (WittPolynomials.CoordIndex dep)))).le]

private theorem graded_image_coordOperator_pow_le (β : WittPolynomials.CoordIndex dep) (i : ℕ)
    {H H' : Set (WittPolynomials.CoordIndex dep → ℕ)}
    (h : ∀ d ∈ H, ∀ d', S.relativeDimensionGain d' β = S.relativeDimensionGain d β + i → (∀ β' ≠ β, S.relativeDimensionGain d' β' = S.relativeDimensionGain d β') → d' ∈ H') :
    (S.m.a.G.sub2 H).mapEnd (S.levelPowerOperator β ^ i) ≤ S.m.a.G.sub2 H' := by
  have hm := S.mu_monomial_has_shift (Finsupp.single β (S.p ^ β.1.2 * i))
  rw [AffineWeightedSystem.levelPowerOperator, ← pow_mul, ← map_pow, MvPolynomial.X_pow_eq_monomial]
  refine (S.m.a.G.map_sub_le_image_of_proj_shift
    (φ := fun d => d + S.p ^ S.linearSubstitution • ⇑(Finsupp.single β (S.p ^ β.1.2 * i)))
    (fun d => by rw [mul_assoc, hm d, ← mul_assoc, S.m.a.G.idem]) H).trans (S.m.a.G.sub_mono_on_support ?_)
  rintro _ ⟨d, hd, rfl⟩ -
  have hp : (0 : ℝ) < (S.p : ℝ) ^ (S.linearSubstitution + β.1.2) := pow_pos (Nat.cast_pos.2 S.hp.out.pos) _
  refine h d hd _ ?_ fun β' hb => ?_
  · simp only [AffineWeightedSystem.relativeDimensionGain, AuxiliaryEstimate.relativeDimensionGain, coordLevel, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Finsupp.single_eq_same]
    rw [Nat.cast_add, add_div, Nat.cast_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow,
      ← mul_assoc, ← pow_add, mul_div_cancel_left₀ _ hp.ne']
  · simp [AffineWeightedSystem.relativeDimensionGain, AuxiliaryEstimate.relativeDimensionGain, Finsupp.single_apply, Ne.symm hb]
private theorem graded_sub_le_lift_bounded_cell : S.m.a.G.sub2 {d | ∀ β', S.relativeDimensionGain d β' ≤ 2 * S.sizeCeiling} ≤
    S.m.lift (S.X.C.cell (S.P.boundedStrip ∩ {ω | ∀ β', S.P.y ω β' ≤ 2 * S.sizeCeiling + 2})) := by
  refine S.m.a.G.scheme_sub_le_sum_pair fun d hd => (S.m.singleton_le_lift_cell d).trans (S.m.mono (S.X.C.cell_mono_ae ?_
    (S.measurableSet_region_y_le _) (HasSubset.Subset.eventuallyLE fun ω ⟨h, hy⟩ =>
      ⟨h, fun β' => by linarith [(abs_le.1 (hy β')).2, hd β']⟩)))
  refine S.P.measurableSet_truncated_strip.inter ?_
  rw [Set.ofPred_forall]
  exact .iInter fun β => measurableSet_le
    ((((measurable_pi_apply β).comp S.P.measurable_y).sub_const _).abs) measurable_const
private theorem graded_piece_operator_estimate (β : WittPolynomials.CoordIndex dep) {J : S.m.N.toSubmoduleModel.endomorphismAlgebra}
    (hIndexJ : J ∈ WittPolynomials.gradedPiece S.p (PrimeFieldClosure2 S.p) (dep := WittPolynomials.slotLengths dep) S.m.a.T
      fun w => w β ≤ 2 * S.p ^ (S.linearSubstitution + β.1.2) ∧ ∀ β' ≠ β, w β' = 0) :
    (S.m.a.G.sub2 {d | S.relativeDimensionGain d β ≤ S.sizeCeiling}).mapEnd
      (evaluate2 S.m.a.T (WittPolynomials.integerWittPoint S.p (PrimeFieldClosure2 S.p) (Pi.single β ((S.p : ℤ) ^ β.1.2))) * J) ≤
      S.m.lift (S.X.Y (Pi.single β (S.p ^ β.1.2)) (Pi.single β 1) 0
        (S.P.A + S.P.Δ - 5 - S.sizeCeiling)) := by
  have hc : ratIndicator {β} = (Pi.single β 1 : WittPolynomials.CoordIndex dep → ℝ≥0) := by
    ext β'
    by_cases h : β' = β <;> simp [ratIndicator, Pi.single_apply, h]
  rw [Sub.mapEnd_mul, ← hc]
  refine (Sub.map_end_mono _ (S.graded_piece_shift_bound hIndexJ _)).trans (S.m.a.G.endoMap_sub_le_sup fun d hd => ?_)
  obtain ⟨d', hd', w, ⟨hw, -⟩, rfl⟩ := hd
  refine S.m.move _ {β} _ _ ?_
  simp only [Finset.sum_singleton, Set.mem_ofPred_eq, AffineWeightedSystem.relativeDimensionGain, AuxiliaryEstimate.relativeDimensionGain, coordLevel, Pi.add_apply,
    Nat.cast_add, add_div] at hd' ⊢
  linarith [(div_le_iff₀ (pow_pos (Nat.cast_pos.2 S.hp.out.pos) (S.linearSubstitution + β.1.2))).2
    (by exact_mod_cast hw : (w β : ℝ) ≤ 2 * _)]
theorem dim_coord_pow_kernel_inf_graded_le (β : WittPolynomials.CoordIndex dep) :
    size2 (Sub.comapEnd (S.levelPowerOperator β ^ S.sizeCeiling) ⊥ ⊓
      S.m.a.G.sub2 {d | S.relativeDimensionGain d β ≤ S.sizeCeiling ∧ ∀ β', S.relativeDimensionGain d β' ≤ 2 * S.sizeCeiling}) ≤
      5 * S.P.ε ^ 2 * (S.P.r * S.P.Δ ^ Fintype.card (WittPolynomials.CoordIndex dep)) := by
  obtain ⟨J, hIndexJ, f, hf, e⟩ := S.h.lift.top β
  rw [← dim_aeval_of_nilpotent_on_sub hf inf_le_left]
  refine le_trans (dim_mono (le_inf (aeval_image_le_of_pow_image_le f inf_le_left fun i hi =>
    ((Sub.map_end_mono _ inf_le_right).trans (S.graded_image_coordOperator_pow_le β i
      (H' := {d | ∀ β', S.relativeDimensionGain d β' ≤ 2 * S.sizeCeiling}) fun d hd d' e₁ e₂ β' => ?_)).trans S.graded_sub_le_lift_bounded_cell)
    ?_)) (S.dim_lift_cell_inf_lift_le β)
  · by_cases hb : β' = β
    · subst hb
      linarith [hd.1, (Nat.cast_le.2 hi : (i : ℝ) ≤ S.sizeCeiling)]
    · exact (e₂ β' hb).trans_le (hd.2 β')
  · erw [← e]
    exact (Sub.map_end_mono _ (inf_le_right.trans (S.m.a.G.sub_mono_on_support fun d hd _ => hd.1))).trans
      (S.graded_piece_operator_estimate β hIndexJ)
private theorem dim_prod_kernel_inf_graded_le (T : Finset (WittPolynomials.CoordIndex dep)) :
    size2 (Sub.comapEnd (S.h.μ (∏ β ∈ T, MvPolynomial.X β ^ (S.p ^ β.1.2 * S.sizeCeiling))) ⊥ ⊓
      S.m.a.G.sub2 {d | (∀ β ∈ T, S.relativeDimensionGain d β ≤ S.sizeCeiling) ∧ ∀ β, S.relativeDimensionGain d β ≤ 2 * S.sizeCeiling}) ≤
      T.card * (5 * S.P.ε ^ 2 * (S.P.r * S.P.Δ ^ Fintype.card (WittPolynomials.CoordIndex dep))) := by
  classical
  induction T using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty, map_one, Finset.card_empty, Nat.cast_zero, zero_mul]
    exact (dim_mono ((Sub.mapEnd_one _).symm.trans_le ((Sub.gc_mapEnd_comapEnd 1).l_le inf_le_left))).trans
      dim_bot.le
  | insert β T hβ ih =>
    rw [Finset.card_insert_of_notMem hβ, Nat.cast_succ, add_one_mul, dim_eq_endo_add_ker (S.levelPowerOperator β ^ S.sizeCeiling)]
    refine add_le_add (ih.trans' (dim_mono (le_inf ((Sub.gc_mapEnd_comapEnd _).le_u ?_)
      ((Sub.map_end_mono _ inf_le_right).trans
        (S.graded_image_coordOperator_pow_le β S.sizeCeiling fun d hd d' e₁ e₂ => ⟨fun β' hb' => ?_, fun β' => ?_⟩)))))
      ((S.dim_coord_pow_kernel_inf_graded_le β).trans' (dim_mono (le_inf inf_le_right (inf_le_left.trans (inf_le_right.trans
        (S.m.a.G.sub_mono_on_support fun d hd _ => ⟨hd.1 β (Finset.mem_insert_self _ _), hd.2⟩))))))
    · rw [← Sub.mapEnd_mul, AffineWeightedSystem.levelPowerOperator, ← pow_mul, ← map_pow, ← map_mul,
        ← mul_comm (MvPolynomial.X β ^ _),
        ← Finset.prod_insert (f := fun β' => MvPolynomial.X β' ^ (S.p ^ β'.1.2 * S.sizeCeiling)) hβ]
      exact (Sub.gc_mapEnd_comapEnd _).l_le inf_le_left
    · rw [e₂ β' (ne_of_mem_of_not_mem hb' hβ)]
      exact hd.1 β' (Finset.mem_insert_of_mem hb')
    · by_cases hb : β' = β
      · subst hb
        linarith [hd.1 β' (Finset.mem_insert_self _ _)]
      · exact (e₂ β' hb).trans_le (hd.2 β')
theorem kernel : size2 (S.nsmul_eq_zero_of_mem_kernel ⊓ S.m.a.G.sub2 {d | ∀ β, S.relativeDimensionGain d β ≤ S.sizeCeiling}) ≤
    5 * Fintype.card (WittPolynomials.CoordIndex dep) * S.P.ε ^ 2 *
      (S.P.r * S.P.Δ ^ Fintype.card (WittPolynomials.CoordIndex dep)) := by
  refine le_trans ?_ ((S.dim_prod_kernel_inf_graded_le Finset.univ).trans_eq (by rw [Finset.card_univ]; ring))
  exact dim_mono (inf_le_inf_left _ (S.m.a.G.sub_mono_on_support fun d hd _ =>
    ⟨fun β _ => hd β, fun β => by linarith [hd β, (Nat.cast_nonneg S.sizeCeiling : (0 : ℝ) ≤ S.sizeCeiling)]⟩))
end AffineWeightedSystem

end AuxiliaryTheory.CoordinateModels.AuxiliaryEstimate
