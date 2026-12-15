/- Reading edition
Combines measure estimates for bounded cells with degree shifts under Witt coordinate
operators to bound the kernel dimension of their product on a graded region.
-/

module

public import P.CoordinateModels.W.WeightedWittBlocksAndLeadingTerms
import P.Auxiliary.E.EndomorphismImagesAndDimensionBounds
import P.Auxiliary.V.ValuedLatticeDistanceLemmas

@[expose] public section

open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.CoordinateModels.AuxiliaryEstimate
open FiniteRankModel SubmoduleModel

private theorem val_inf_le_val_inf_add {L : Type*} [CompleteValuedLattice L] {V V' Y T E Z : L} (hV : IsCompl V V')
    (hY : Y = Y ⊓ V ⊔ Y ⊓ V') (hE : E ≤ V) (hDataZ : Z ≤ Y ⊔ V' ⊔ T) : val (E ⊓ Z) ≤ val (E ⊓ Y) + val T := by
  have cut : V ⊓ (Y ⊔ V') ≤ Y := by
    have h : Y ⊔ V' ≤ Y ⊓ V ⊔ V' := sup_le (hY.le.trans (sup_le_sup_left inf_le_right _)) le_sup_right
    refine (inf_le_inf_left V h).trans ?_
    rw [inf_comm, sup_inf_assoc_of_le _ inf_le_right, hV.symm.inf_eq_bot, sup_bot_eq]
    exact inf_le_left
  have h₁ : val (E ⊓ Z) ≤ val (E ⊓ (Y ⊔ V' ⊔ T)) := ValuedLattice.val_mono (inf_le_inf_left E hDataZ)
  have h₂ := ValuedLattice.val_inf_sub_le_of_le E (le_sup_left : Y ⊔ V' ≤ Y ⊔ V' ⊔ T)
  have h₃ := ValuedLattice.val_sup_add_val_inf2 (Y ⊔ V') T
  have h₄ := CompleteValuedLattice.val_nonneg ((Y ⊔ V') ⊓ T)
  have h₅ : val (E ⊓ (Y ⊔ V')) ≤ val (E ⊓ Y) :=
    ValuedLattice.val_mono (le_inf inf_le_left ((inf_le_inf_right _ hE).trans cut))
  linarith

section DimensionTheory3
variable {K : Type} [Field K] {M : FiniteRankModel.{0} K}

private theorem dim_aeval_of_nilpotent_on_sub {g : M.toSubmoduleModel.endomorphismAlgebra} {f : Polynomial K} (hf : f.coeff 0 = 1) {n : ℕ} {A : M.Sub Unit}
    (hA : A ≤ Sub.comapEnd (g ^ n) ⊥) : size2 (A.mapEnd (Polynomial.aeval g f) : M.Sub Unit) = size2 A := by
  have hCoprimeX : IsCoprime f Polynomial.X := ⟨1, -f.divX, by
    have h := Polynomial.X_mul_divX_add f
    rw [hf, Polynomial.C_1] at h
    linear_combination -h⟩
  obtain ⟨a, b, hab⟩ := hCoprimeX.pow_right (n := n)
  have one : Polynomial.aeval g a * Polynomial.aeval g f + Polynomial.aeval g b * g ^ n = 1 := by
    simpa using congrArg (Polynomial.aeval g) hab
  have bot : A ⊓ Sub.comapEnd (Polynomial.aeval g f) ⊥ = ⊥ := by
    refine le_bot_iff.1 ((Sub.mapEnd_one _).ge.trans ?_)
    rw [← one]
    refine (Sub.mapEnd_add_le _ _ _).trans (sup_le ?_ ?_) <;> rw [Sub.mapEnd_mul] <;>
      refine (Sub.map_end_mono _ ((Sub.gc_mapEnd_comapEnd _).l_le ?_)).trans (Sub.endoMap_bot _).le
    exacts [inf_le_right, inf_le_left.trans hA]
  rw [dim_eq_endo_add_ker (Polynomial.aeval g f) A, bot, dim_bot, add_zero]

private theorem aeval_image_le_of_pow_image_le {g : M.toSubmoduleModel.endomorphismAlgebra} (f : Polynomial K) {n : ℕ} {A B : M.Sub Unit}
    (hA : A ≤ Sub.comapEnd (g ^ n) ⊥) (h : ∀ i ≤ n, A.mapEnd (g ^ i) ≤ B) : A.mapEnd (Polynomial.aeval g f) ≤ B := by
  rw [Polynomial.aeval_eq_sum_range]
  refine Sub.endoMap_sum_le fun i _ => (Sub.endoMap_smul_le _ _ _).trans ?_
  rcases le_total i n with hi | hi
  · exact h i hi
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hi
    rw [pow_add, Sub.mapEnd_mul]
    exact ((Sub.map_end_mono _ ((Sub.gc_mapEnd_comapEnd _).l_le hA)).trans (Sub.endoMap_bot _).le).trans bot_le
end DimensionTheory3

variable {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ}

namespace AffineWeightedSystem
variable (S : AffineWeightedSystem dep)

private theorem ceil_N_lt_add_one : (S.sizeCeiling : ℝ) < S.P.N + 1 := Nat.ceil_lt_add_one S.N_pos.le

private theorem eight_le_N : 8 ≤ S.P.N := by
  have h₁ := S.eight_le_delta
  have h₂ := S.ok.scaled_card_mul_epsilon_le_one
  have h₃ := S.ok.ε_pos
  have h₄ : (0 : ℝ) ≤ Fintype.card (WittPolynomials.CoordIndex dep) * S.P.ε := by positivity
  rw [S.ok.delta_eq_eps_mul_N] at h₁
  nlinarith [S.N_pos]

private theorem measurableSet_region_y_le (c : ℝ) :
    MeasurableSet (S.P.boundedStrip ∩ {ω | ∀ β' : WittPolynomials.CoordIndex dep, S.P.y ω β' ≤ c}) := by
  have := S.P.measurable_y (B := WittPolynomials.CoordIndex dep)
  refine S.P.measurableSet_truncated_strip.inter ?_
  measurability

private theorem second_nonneg_lt_y {ω : logT (WittPolynomials.CoordIndex dep)} (h : ω ∈ S.P.boundedStrip) (β : WittPolynomials.CoordIndex dep) :
    0 ≤ (ω β).2 ∧ (ω β).2 < S.P.y ω β := by
  have h₁ := (h.1 β).2
  simp only [lowerUnit] at h₁
  exact ⟨(h.2 β).1, by simp only [Orthogonal2.y]; linarith⟩

private theorem measure_region_y_le_bound : (coordinateFamily (coordLevel dep) S.κ).real (S.P.boundedStrip ∩ {ω | ∀ β', S.P.y ω β' ≤ 2 * S.sizeCeiling + 2}) ≤
    2 * (S.P.r * (3 * S.P.N) ^ Fintype.card (WittPolynomials.CoordIndex dep)) := by
  have hN := S.eight_le_N
  have hParamBound := S.ceil_N_lt_add_one
  let G : Set (WittPolynomials.CoordIndex dep → ℝ) := Set.Icc 0 fun _ => 3 * S.P.N
  have sub : S.P.boundedStrip ∩ {ω | ∀ β', S.P.y ω β' ≤ 2 * S.sizeCeiling + 2} ⊆ S.P.secondCoordSlice G := fun ω h =>
    ⟨h.1.1, fun β => (S.second_nonneg_lt_y h.1 β).1, fun β => by linarith [(S.second_nonneg_lt_y h.1 β).2, h.2 β]⟩
  have hVolumeG : volume.real G = (3 * S.P.N) ^ Fintype.card (WittPolynomials.CoordIndex dep) := by
    rw [measureReal_def, Real.volume_Icc_pi_toReal fun _ => by simp only [Pi.zero_apply]; linarith]
    simp
  have flat := S.ok.hBoxMeasLo G measurableSet_Icc fun x hx β => ⟨hx.1 β, by linarith [hx.2 β]⟩
  rw [hVolumeG] at flat
  have pos : 0 ≤ S.P.r * (3 * S.P.N) ^ Fintype.card (WittPolynomials.CoordIndex dep) := by have := S.ok.r_pos; positivity
  have small : 10 * Fintype.card (WittPolynomials.CoordIndex dep) * S.P.ε ≤ 1 := by nlinarith [S.ok.scaled_card_mul_epsilon_le_one, S.ok.ε_pos]
  refine (measureReal_mono sub).trans ?_
  nlinarith [(abs_le.1 flat).2, mul_le_mul_of_nonneg_right small pos]

private theorem dim_cell_inf_shift_le (β : WittPolynomials.CoordIndex dep) :
    size2 (S.X.C.cell (S.P.boundedStrip ∩ {ω | ∀ β', S.P.y ω β' ≤ 2 * S.sizeCeiling + 2}) ⊓
      S.X.Y (Pi.single β (S.p ^ β.1.2)) (Pi.single β 1) 0 (S.P.A + S.P.Δ - 5 - S.sizeCeiling)) ≤
      2 * (S.P.ε ^ 2 * (S.P.r * S.P.Δ ^ Fintype.card (WittPolynomials.CoordIndex dep))) := by
  refine (S.X.meet β _ (S.P.A + S.P.Δ - 2 * S.sizeCeiling - 2) _ S.P.s (S.measurableSet_region_y_le _) S.ok.hSNonneg
    fun ω h => ⟨?_, ?_⟩).trans ?_
  · have := h.2 β
    simp only [Orthogonal2.y] at this
    linarith
  · obtain ⟨h₀, h₁⟩ := S.second_nonneg_lt_y h.1 β
    have importedHeightGapProof := S.ok.importedHeightGapProof β
    simp only [Orthogonal2.y] at h₁
    have hj : (0 : ℝ) < (coordLevel dep β : ℝ) + 1 := by positivity
    have key : (ω β).1 + (coordLevel dep β * (ω β).1 + (ω β).2) / (coordLevel dep β + 1) + (S.P.A + S.P.Δ) / (coordLevel dep β + 1) ≤
        2 * (S.P.A + S.P.Δ) := by
      rw [add_assoc, ← add_div, ← le_sub_iff_add_le', div_le_iff₀ hj]
      nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) (coordLevel dep β)) (h₀.trans h₁.le)]
    linarith [S.ceil_N_lt_add_one, S.N_pos]
  · rw [S.X.law]
    refine (mul_le_mul_of_nonneg_left S.measure_region_y_le_bound (Real.exp_pos _).le).trans ?_
    nlinarith [mul_le_mul_of_nonneg_left S.ok.small S.ok.r_pos.le]

theorem dim_lift_cell_inf_lift_le (β : WittPolynomials.CoordIndex dep) :
    size2 (S.m.lift (S.X.C.cell (S.P.boundedStrip ∩ {ω | ∀ β', S.P.y ω β' ≤ 2 * S.sizeCeiling + 2})) ⊓
      S.m.lift (S.X.Y (Pi.single β (S.p ^ β.1.2)) (Pi.single β 1) 0 (S.P.A + S.P.Δ - 5 - S.sizeCeiling))) ≤
      5 * S.P.ε ^ 2 * (S.P.r * S.P.Δ ^ Fintype.card (WittPolynomials.CoordIndex dep)) := by
  have meet := S.dim_cell_inf_shift_le β
  set E := S.X.C.cell (S.P.boundedStrip ∩ {ω | ∀ β', S.P.y ω β' ≤ 2 * S.sizeCeiling + 2}) with hE
  set Y := S.X.Y (Pi.single β (S.p ^ β.1.2)) (Pi.single β 1) 0 (S.P.A + S.P.Δ - 5 - S.sizeCeiling) with hY
  let T : Set (logT (WittPolynomials.CoordIndex dep)) := {ω | ∃ β, S.P.R ≤ (ω β).2}
  have hT : MeasurableSet T := by measurability
  have hV := S.P.measurableSet_sum_strip (B := WittPolynomials.CoordIndex dep)
  have hK : S.X.baseKernel S.P ≤ S.X.C.cell S.P.sumStripᶜ ⊔ S.X.C.cell T := by
    rw [← S.X.C.cellUnion _ _ hV.compl hT]
    refine S.X.C.cell_mono_ae (S.P.measurableSet_lower_region.diff S.P.measurableSet_truncated_strip) (hV.compl.union hT)
      (LE.le.eventuallySubset fun ω h => ?_)
    by_contra hω
    simp only [Set.mem_union, Set.mem_compl_iff, not_or, not_not, T, Set.mem_ofPred_eq, not_exists, not_le] at hω
    exact h.2 ⟨hω.1, fun β' => ⟨(h.1 β').2, hω.2 β'⟩⟩
  have keep : Y = Y ⊓ S.X.C.cell S.P.sumStrip ⊔ Y ⊓ S.X.C.cell S.P.sumStripᶜ :=
    S.X.shifted_step_split_sum_cell β _ {v | ∀ β', S.P.A ≤ v β' ∧ v β' < S.P.A + S.P.Δ} (by measurability)
  have hInfDimLe : size2 (E ⊓ (Y ⊓ S.X.M S.P ⊔ S.X.baseKernel S.P)) ≤ size2 (E ⊓ Y) + val (S.X.C.cell T) :=
    val_inf_le_val_inf_add (S.X.C.cell_isCompl hV) keep
      (S.X.C.cell_mono_ae (S.measurableSet_region_y_le _) hV (LE.le.eventuallySubset fun ω h => h.1.1))
      (by rw [sup_assoc]; exact sup_le_sup inf_le_left hK)
  rw [S.X.C.valCell T hT, S.X.law] at hInfDimLe
  rw [← S.m.liftEq Y, ← S.m.lift_inf _ _ le_sup_right]
  refine (S.m.upperBound5 _).trans ?_
  have pos : 0 ≤ S.P.ε ^ 2 * (S.P.r * S.P.Δ ^ Fintype.card (WittPolynomials.CoordIndex dep)) := measureReal_nonneg.trans S.ok.tail
  linarith [dim_mono (inf_le_left : E ⊓ (Y ⊓ S.X.M S.P ⊔ S.X.baseKernel S.P) ⊓ S.X.M S.P ≤ _), S.ok.tail,
    dim_nonneg (E ⊓ (Y ⊓ S.X.M S.P ⊔ S.X.baseKernel S.P) ⊓ S.X.baseKernel S.P)]

private theorem coordOperator_pow_eq (β : WittPolynomials.CoordIndex dep) (i : ℕ) :
    S.levelPowerOperator β ^ i = S.h.μ (MvPolynomial.X β ^ (S.p ^ β.1.2 * i)) := by
  rw [levelPowerOperator, ← pow_mul, map_pow]

private theorem graded_image_coordOperator_pow_le (β : WittPolynomials.CoordIndex dep) (i : ℕ) {H H' : Set (WittPolynomials.CoordIndex dep → ℕ)}
    (h : ∀ d ∈ H, ∀ d', S.relativeDimensionGain d' β = S.relativeDimensionGain d β + i → (∀ β' ≠ β, S.relativeDimensionGain d' β' = S.relativeDimensionGain d β') → d' ∈ H') :
    (S.m.a.G.sub2 H).mapEnd (S.levelPowerOperator β ^ i) ≤ S.m.a.G.sub2 H' := by
  have mv := S.mu_monomial_has_shift (Finsupp.single β (S.p ^ β.1.2 * i))
  rw [← MvPolynomial.X_pow_eq_monomial, ← coordOperator_pow_eq] at mv
  refine (S.m.a.G.map_sub_le_image_of_proj_shift (fun d => (?_ : _ = _ * S.m.a.G.π d).trans (congrArg (· * _) (mv d))) H).trans
    (S.m.a.G.sub_mono_on_support ?_)
  · rw [mul_assoc, S.m.a.G.idem]
  · rintro _ ⟨d, hd, rfl⟩ -
    refine h d hd _ ?_ fun β' hβ => ?_
    · have hp : (S.p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 S.hp.out.ne_zero
      simp only [AuxiliaryEstimate.relativeDimensionGain, Pi.add_apply, Pi.smul_apply, Finsupp.single_eq_same, smul_eq_mul]
      push_cast
      field_simp
      ring
    · simp [AuxiliaryEstimate.relativeDimensionGain, Finsupp.single_eq_of_ne hβ]

private theorem graded_sub_le_lift_bounded_cell : S.m.a.G.sub2 {d | ∀ β', S.relativeDimensionGain d β' ≤ 2 * S.sizeCeiling} ≤
    S.m.lift (S.X.C.cell (S.P.boundedStrip ∩ {ω | ∀ β', S.P.y ω β' ≤ 2 * S.sizeCeiling + 2})) := by
  refine S.m.a.G.scheme_sub_le_sum_pair fun d hd => (S.m.singleton_le_lift_cell d).trans (S.m.mono (S.X.C.cell_mono_ae ?_ (S.measurableSet_region_y_le _)
    (LE.le.eventuallySubset fun ω h => ⟨h.1, fun β' => ?_⟩)))
  · have := S.P.measurable_y (B := WittPolynomials.CoordIndex dep)
    refine S.P.measurableSet_truncated_strip.inter ?_
    measurability
  · linarith [(abs_le.1 (h.2 β')).2, hd β']

private theorem graded_piece_operator_estimate (β : WittPolynomials.CoordIndex dep) {J : S.m.N.toSubmoduleModel.endomorphismAlgebra}
    (hIndexJ : J ∈ WittPolynomials.gradedPiece S.p (PrimeFieldClosure2 S.p) (dep := WittPolynomials.slotLengths dep) S.m.a.T
      fun w => w β ≤ 2 * S.p ^ (S.linearSubstitution + β.1.2) ∧ ∀ β' ≠ β, w β' = 0) :
    (S.m.a.G.sub2 {d | S.relativeDimensionGain d β ≤ S.sizeCeiling}).mapEnd
      (evaluate2 S.m.a.T (WittPolynomials.integerWittPoint S.p (PrimeFieldClosure2 S.p) (Pi.single β ((S.p : ℤ) ^ β.1.2))) * J) ≤
      S.m.lift (S.X.Y (Pi.single β (S.p ^ β.1.2)) (Pi.single β 1) 0 (S.P.A + S.P.Δ - 5 - S.sizeCeiling)) := by
  have rat_indicator_eq_pencil_box : ratIndicator {β} = Pi.single β 1 := by
    funext β'
    simp [ratIndicator, Pi.single_apply]
  rw [Sub.mapEnd_mul, ← rat_indicator_eq_pencil_box]
  refine (Sub.map_end_mono _ (S.graded_piece_shift_bound hIndexJ _)).trans (S.m.a.G.endoMap_sub_le_sup ?_)
  rintro _ ⟨d, hd, w, hw, rfl⟩
  refine S.m.move _ _ _ _ ?_
  have hp : (0 : ℝ) < (S.p : ℝ) ^ (S.linearSubstitution + β.1.2) := pow_pos (Nat.cast_pos.2 S.hp.out.pos) _
  have hw' : (w β : ℝ) / (S.p : ℝ) ^ (S.linearSubstitution + β.1.2) ≤ 2 := (div_le_iff₀ hp).2 (by exact_mod_cast hw.1)
  have add : S.relativeDimensionGain (d + w) β = S.relativeDimensionGain d β + (w β : ℝ) / (S.p : ℝ) ^ (S.linearSubstitution + β.1.2) := by
    simp only [AuxiliaryEstimate.relativeDimensionGain, Pi.add_apply, Nat.cast_add, add_div]
  rw [Finset.sum_singleton]
  linarith [show S.relativeDimensionGain d β ≤ S.sizeCeiling from hd]

theorem dim_coord_pow_kernel_inf_graded_le (β : WittPolynomials.CoordIndex dep) :
    size2 (Sub.comapEnd (S.levelPowerOperator β ^ S.sizeCeiling) ⊥ ⊓ S.m.a.G.sub2 {d | S.relativeDimensionGain d β ≤ S.sizeCeiling ∧ ∀ β', S.relativeDimensionGain d β' ≤ 2 * S.sizeCeiling}) ≤
      5 * S.P.ε ^ 2 * (S.P.r * S.P.Δ ^ Fintype.card (WittPolynomials.CoordIndex dep)) := by
  obtain ⟨J, hIndexJ, f, hf, e⟩ := S.h.lift.top β
  replace e : _ = Polynomial.aeval (S.levelPowerOperator β) f := e
  rw [← dim_aeval_of_nilpotent_on_sub hf inf_le_left]
  refine (dim_mono (le_inf ?_ ?_)).trans (S.dim_lift_cell_inf_lift_le β)
  · refine (aeval_image_le_of_pow_image_le f inf_le_left fun i hi => ?_).trans S.graded_sub_le_lift_bounded_cell
    refine (Sub.map_end_mono _ inf_le_right).trans (S.graded_image_coordOperator_pow_le β i fun d hd d' h₁ h₂ β' => ?_)
    rcases eq_or_ne β' β with rfl | hβ
    · linarith [hd.1, (Nat.cast_le (α := ℝ)).2 hi]
    · exact (h₂ β' hβ).trans_le (hd.2 β')
  · rw [← e]
    exact (Sub.map_end_mono _ (inf_le_right.trans (S.m.a.G.sub_mono_on_support fun d hd _ => hd.1))).trans (S.graded_piece_operator_estimate β hIndexJ)

private theorem dim_prod_kernel_inf_graded_le (T : Finset (WittPolynomials.CoordIndex dep)) :
    size2 (Sub.comapEnd (S.h.μ (∏ β ∈ T, MvPolynomial.X β ^ (S.p ^ β.1.2 * S.sizeCeiling))) ⊥ ⊓
      S.m.a.G.sub2 {d | (∀ β ∈ T, S.relativeDimensionGain d β ≤ S.sizeCeiling) ∧ ∀ β, S.relativeDimensionGain d β ≤ 2 * S.sizeCeiling}) ≤
      T.card * (5 * S.P.ε ^ 2 * (S.P.r * S.P.Δ ^ Fintype.card (WittPolynomials.CoordIndex dep))) := by
  induction T using Finset.induction_on with
  | empty =>
    have bot : Sub.comapEnd (1 : S.m.N.toSubmoduleModel.endomorphismAlgebra) (⊥ : S.m.N.Sub Unit) = ⊥ :=
      le_bot_iff.1 ((Sub.mapEnd_one _).ge.trans ((Sub.gc_mapEnd_comapEnd _).l_u_le _))
    simp [bot, dim_bot]
  | insert β T hβ ih =>
    rw [dim_eq_endo_add_ker (S.levelPowerOperator β ^ S.sizeCeiling), Finset.card_insert_of_notMem hβ, Nat.cast_succ, add_one_mul,
      Finset.prod_insert hβ, mul_comm (MvPolynomial.X β ^ _), map_mul, ← coordOperator_pow_eq]
    refine add_le_add ((dim_mono (le_inf ?_ ?_)).trans ih) ((dim_mono (le_inf inf_le_right ?_)).trans (S.dim_coord_pow_kernel_inf_graded_le β))
    · refine (Sub.gc_mapEnd_comapEnd _).le_u ?_
      rw [← Sub.mapEnd_mul]
      exact (Sub.gc_mapEnd_comapEnd _).l_le inf_le_left
    · refine (Sub.map_end_mono _ inf_le_right).trans
        (S.graded_image_coordOperator_pow_le β _ fun d hd d' h₁ h₂ => ⟨fun β' h => ?_, fun β' => ?_⟩)
      · exact (h₂ β' (ne_of_mem_of_not_mem h hβ)).trans_le (hd.1 β' (Finset.mem_insert_of_mem h))
      · rcases eq_or_ne β' β with rfl | h
        · linarith [hd.1 β' (Finset.mem_insert_self _ _)]
        · exact (h₂ β' h).trans_le (hd.2 β')
    · exact inf_le_left.trans (inf_le_right.trans
        (S.m.a.G.sub_mono_on_support fun d hd _ => ⟨hd.1 β (Finset.mem_insert_self _ _), hd.2⟩))

theorem kernel : size2 (S.monomialActionKernel ⊓ S.m.a.G.sub2 {d | ∀ β, S.relativeDimensionGain d β ≤ S.sizeCeiling}) ≤
    5 * Fintype.card (WittPolynomials.CoordIndex dep) * S.P.ε ^ 2 * (S.P.r * S.P.Δ ^ Fintype.card (WittPolynomials.CoordIndex dep)) := by
  refine le_trans (dim_mono (inf_le_inf_left _ (S.m.a.G.sub_mono_on_support fun d hd _ => ?_)))
    ((S.dim_prod_kernel_inf_graded_le Finset.univ).trans_eq ?_)
  · exact ⟨fun β _ => hd β, fun β => by linarith [hd β, Nat.cast_nonneg (α := ℝ) S.sizeCeiling]⟩
  · rw [Finset.card_univ]
    ring
end AffineWeightedSystem

end AuxiliaryTheory.CoordinateModels.AuxiliaryEstimate
