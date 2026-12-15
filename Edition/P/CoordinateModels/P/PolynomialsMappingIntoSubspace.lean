/- Reading edition
Defines the submodule of polynomials whose image lands in a target subspace, records
weighted degree identities and relative dimension bounds, and shows high-weight monomial
spans map into base and threshold subspaces under general position.
-/

module

public import P.CoordinateModels.T.TruncatedSliceDimensionEstimates
public import P.Auxiliary.E.EndomorphismImagesOfSubobjects

@[expose] public section

open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.CoordinateModels.AuxiliaryEstimate.WeightedRegionComparison
open FiniteRankModel SubmoduleModel

variable {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ}

omit [DecidableEq ι] in
theorem weighted_degree_eq_sum (p : ℕ) (ω : ι → ℝ) (a : WittPolynomials.WittMultiIndex dep) :
    WittPolynomials.dualIndexWeight p ω a = ∑ β : WittPolynomials.CoordIndex dep, ω β.1.1 * (a β / (p : ℝ) ^ β.1.2)
        := by
  rw [WittPolynomials.dualIndexWeight, Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp)]
  exact Finset.sum_congr rfl fun β _ => by rw [nsmul_eq_mul]; ring

omit [Fintype ι] [DecidableEq ι] in
theorem restrict_support_le_of_monomials {K : Type} [Field K] {s : Set (WittPolynomials.WittMultiIndex dep)} {U : Submodule
    K (WittPolynomials.CoordPolynomial K dep)}
    (h : ∀ a ∈ s, MvPolynomial.monomial a 1 ∈ U) : MvPolynomial.restrictSupport K s ≤ U := by
  rw [MvPolynomial.restrictSupport_eq_span]
  exact Submodule.span_le.2 (Set.image_subset_iff.2 h)

theorem rat_indicator_eq_indicator_weight (T : Finset ι) (β : WittPolynomials.CoordIndex dep) : (ratIndicator (four_point_height_bound dep T) β : ℝ) =
    WittPolynomials.indicatorWeight2 T β.1.1 := by
  by_cases h : β.1.1 ∈ T <;> simp [ratIndicator, four_point_height_bound, WittPolynomials.indicatorWeight2, h]

theorem sum_indicator_mul_eq {B : Type} [Fintype B] [DecidableEq B] (T : Finset B) (f : B → ℝ) :
    ∑ β, (ratIndicator T β : ℝ) * f β = ∑ β ∈ T, f β := by
  simp [ratIndicator, apply_ite (fun x : ℝ≥0 => (x : ℝ)), ite_mul, Finset.sum_ite_mem]

variable (S : AffineWeightedSystem dep)

def polysMappingInto (t : WittPolynomials.CoordIndex dep → ℕ) (L : S.m.N.Sub Unit) : Submodule (PrimeFieldClosure2 S.p)
    (WittPolynomials.CoordPolynomial (PrimeFieldClosure2 S.p) dep) where
  carrier := {φ | (S.leadingCoefficientSpace t).mapEnd (S.h.ϱ φ) ≤ L}
  add_mem' {φ ψ} hφ hψ := by
    rw [Set.mem_ofPred_eq, map_add]
    exact (Sub.mapEnd_add_le _ _ _).trans (sup_le hφ hψ)
  zero_mem' := by
    rw [Set.mem_ofPred_eq, map_zero, Sub.mapEnd_zero]
    exact bot_le
  smul_mem' c φ hφ := by
    rw [Set.mem_ofPred_eq, map_smul]
    exact (Sub.endoMap_smul_le _ _ _).trans hφ

private theorem mem_polysMappingInto_iff {t : WittPolynomials.CoordIndex dep → ℕ} {L : S.m.N.Sub Unit} {φ} :
    φ ∈ polysMappingInto S t L ↔ (S.leadingCoefficientSpace t).mapEnd (S.h.ϱ φ) ≤ L := Iff.rfl

theorem prime_cast_pos : (0 : ℝ) < S.p := by
  exact_mod_cast S.hp.out.pos
theorem one_le_prime_pow (k : ℕ) : (1 : ℝ) ≤ (S.p : ℝ) ^ k := by
  exact one_le_pow₀ (by exact_mod_cast S.hp.out.one_lt.le)
theorem relative_gain_add (d w : WittPolynomials.CoordIndex dep → ℕ) (β : WittPolynomials.CoordIndex dep) :
    S.relativeDimensionGain (d + w) β = S.relativeDimensionGain d β + w β / (S.p : ℝ) ^ (S.linearSubstitution + β.1.2) := by
  simp [AffineWeightedSystem.relativeDimensionGain, AuxiliaryEstimate.relativeDimensionGain, add_div]
theorem card_mul_delta_le_hundredth : Fintype.card (WittPolynomials.CoordIndex dep) * S.P.Δ ≤ S.P.N / 100 := by
  have h := mul_le_mul_of_nonneg_right S.ok.scaled_card_mul_epsilon_le_one S.N_pos.le
  have := mul_pos S.ok.ε_pos S.N_pos
  rw [S.ok.delta_eq_eps_mul_N]
  nlinarith

private theorem card_mul_delta_add_two_le :
    Fintype.card (WittPolynomials.CoordIndex dep) * (S.P.Δ + 2) ≤ 2 * (Fintype.card (WittPolynomials.CoordIndex
        dep) * S.P.Δ) := by
  nlinarith [S.eight_le_delta, (Nat.cast_nonneg _ : (0 : ℝ) ≤ Fintype.card (WittPolynomials.CoordIndex dep))]

variable {S} {t : WittPolynomials.CoordIndex dep → ℕ} {C₀ : ℝ}
theorem relative_gain_bounds_of_mem (h : S.GeneralPosition2 t C₀) {s : WittPolynomials.WittMultiIndex dep} {d : WittPolynomials.CoordIndex dep → ℕ}
    (hd : d ∈ S.degreeBlock (t + s)) (β : WittPolynomials.CoordIndex dep) :
    2 * S.P.Δ + s β / (S.p : ℝ) ^ β.1.2 ≤ S.relativeDimensionGain d β ∧ S.relativeDimensionGain d β ≤ 3 * S.P.Δ + 1 + s β / (S.p : ℝ) ^
        β.1.2 := by
  obtain ⟨h1, h2⟩ := S.mem_degreeBlock_iff_scaledDegree.1 hd β
  have h3 : 1 / (S.p : ℝ) ^ β.1.2 ≤ 1 := div_le_one_of_le₀ (one_le_prime_pow S _) (pow_pos (prime_cast_pos S) _).le
  simp only [Pi.add_apply, Nat.cast_add, add_div] at h1 h2
  constructor <;> linarith [h.low β, h.high β]

theorem low_degree_le_maps_into_core (h : S.GeneralPosition2 t C₀) : WittPolynomials.dualWeightGE S.p dep (PrimeFieldClosure2 S.p) 1 S.P.N ≤ polysMappingInto S t
    (S.m.lift (S.X.CoordPolynomial S.P)) := by
  refine restrict_support_le_of_monomials fun a ha => (S.rho_monomial_map_le_weight_blocks a t).trans
    ((S.m.a.G.sub_mono_on_support fun d hd _ => ?_).trans S.high_degrees_le_lift_exceptional)
  obtain ⟨s, hs, hd⟩ := hd
  have key := Finset.sum_le_sum fun β (_ : β ∈ Finset.univ) => (relative_gain_bounds_of_mem h hd β).1
  have ha : S.P.N ≤ _ := ha
  rw [← hs 1, weighted_degree_eq_sum] at ha
  simp [Finset.sum_add_distrib] at key ha
  have := card_mul_delta_add_two_le S
  show _ ≤ _
  linarith

theorem map_vector_le_of_mem {Z : S.Ω.Sub Unit} {v : LayeredIndex S.p dep S.P.N → PrimeFieldClosure2 S.p}
    (hWitness : ∑ a, v a • MvPolynomial.monomial a.1 1 ∈ polysMappingInto S t (S.m.lift Z)) : (S.leadingCoefficientSpace t).mapVector v ≤
             S.blockRelationSpace t Z := by
  refine le_inf (Sub.le_iff_pointwise.2 fun x hx => ?_) (Sub.le_iff_pointwise.2 fun x hx => ?_) <;>
    obtain ⟨w, hw, rfl⟩ := Sub.mem_vectorImage.1 hx
  · exact Sub.mem_step_iff_fixed.2 fun i => by simpa [Pi.smul_def] using (S.leadingCoefficientSpace t).1.smul_mem (v i) hw
  · have := Sub.le_iff_pointwise.1 ((mem_polysMappingInto_iff S).1 hWitness) (Submodule.mem_map_of_mem hw)
    refine Submodule.mem_comap.2 ?_
    convert this using 1
    funext u
    simp [endMatrixAction_apply, AffineWeightedSystem.monomialActionMatrix, map_sum, map_smul]

theorem lift_le_lift_inf_sup (Y : S.Ω.Sub Unit) : S.m.lift Y ≤ S.m.lift (S.X.M S.P ⊓ Y ⊔ S.X.CoordPolynomial S.P) := by
  exact (S.m.liftEq Y).ge.trans (S.m.mono (sup_le_sup (inf_comm _ _).le S.baseKernel_le_exceptional))

theorem graded_piece_map_le {f : S.m.N.toSubmoduleModel.endomorphismAlgebra} (hf : f ∈ WittPolynomials.gradedPiece S.p (PrimeFieldClosure2 S.p) (dep :=
    WittPolynomials.slotLengths dep) S.m.a.T
    fun w => (S.p : ℝ) ≤ ∑ β, (w β : ℝ) / (S.p : ℝ) ^ (S.linearSubstitution + β.1.2)) (U : S.m.N.Sub Unit) :
    U.mapEnd f ≤ S.m.lift (S.X.CoordPolynomial S.P) := by
  refine (Sub.map_end_mono f le_top).trans ?_
  rw [← S.m.a.G.sub_univ]
  refine (S.graded_piece_shift_bound hf _).trans ((S.m.a.G.sub_mono_on_support fun d hd _ => ?_).trans S.high_degrees_le_lift_exceptional)
  obtain ⟨d', -, w, hw, rfl⟩ := hd
  have h0 : ∀ β, 0 ≤ S.relativeDimensionGain d' β := fun β => by simp only [AffineWeightedSystem.relativeDimensionGain, AuxiliaryEstimate.relativeDimensionGain]; positivity
  have := card_mul_delta_add_two_le S
  have := card_mul_delta_le_hundredth S
  show _ ≤ _
  simp only [relative_gain_add, Finset.sum_add_distrib]
  linarith [Finset.sum_nonneg fun β (_ : β ∈ Finset.univ) => h0 β, S.ok.five_mul_N_le_R, S.cut, S.N_pos,
      S.eight_le_delta]

theorem graded_map_le_of_low_weight (h : S.GeneralPosition2 t C₀) (z : WittPolynomials.CoordIndex dep → ℤ) (T : Finset ι) {θ : ℝ} {a :
    WittPolynomials.WittMultiIndex dep}
    (ha : WittPolynomials.dualIndexWeight S.p (WittPolynomials.indicatorWeight2 T) a ≤ θ - 3 * Fintype.card
        (WittPolynomials.CoordIndex dep) * S.P.Δ) {J : S.m.N.toSubmoduleModel.endomorphismAlgebra}
    (hIndexJ : J ∈ WittPolynomials.gradedPiece S.p (PrimeFieldClosure2 S.p) (dep := WittPolynomials.slotLengths dep) S.m.a.T fun w =>
             ∀ β, w β ≤ 2 * S.p ^ (S.linearSubstitution + β.1.2)) :
    (S.leadingCoefficientSpace t).mapEnd
        (WittPolynomials.val (dep := WittPolynomials.slotLengths dep) S.m.a.T (WittPolynomials.integerWittPoint S.p (PrimeFieldClosure2
            S.p) z) * J * S.h.ϱ (MvPolynomial.monomial a 1)) ≤
      S.m.lift (S.X.Y z (ratIndicator (four_point_height_bound dep T)) 0 ((four_point_height_bound dep T).card * S.P.A - θ)) := by
  rw [Sub.mapEnd_mul, Sub.mapEnd_mul]
  refine (Sub.map_end_mono _ (Sub.map_end_mono _ (S.rho_monomial_map_le_weight_blocks a t))).trans
    ((Sub.map_end_mono _ (S.graded_piece_shift_bound hIndexJ _)).trans (S.m.a.G.endoMap_sub_le_sup fun d hd => S.m.move _ _ d
        _ ?_))
  obtain ⟨d', ⟨s, hs, hd'⟩, w, hw, rfl⟩ := hd
  have hb : ∀ β, (w β : ℝ) / (S.p : ℝ) ^ (S.linearSubstitution + β.1.2) ≤ 2 := fun β => by
    rw [div_le_iff₀ (pow_pos (prime_cast_pos S) _)]; exact_mod_cast hw β
  have key : ∑ β ∈ four_point_height_bound dep T, (S.P.A - (2 * S.P.Δ + 6) - (s β : ℝ) / (S.p : ℝ) ^ β.1.2) ≤
      ∑ β ∈ four_point_height_bound dep T, (S.P.A + S.P.Δ - 3 - S.relativeDimensionGain (d' + w) β) :=
    Finset.sum_le_sum fun β _ => by
      have := (relative_gain_bounds_of_mem h hd' β).2; rw [relative_gain_add]; linarith [hb β]
  rw [← hs, weighted_degree_eq_sum] at ha
  simp only [← rat_indicator_eq_indicator_weight, sum_indicator_mul_eq] at ha
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib] at key
  have hc : ((four_point_height_bound dep T).card : ℝ) ≤ Fintype.card (WittPolynomials.CoordIndex dep) := by
    exact_mod_cast Finset.card_le_univ _
  have := S.eight_le_delta
  simp only [Finset.sum_const, nsmul_eq_mul] at key
  nlinarith

theorem shifted_low_weight_le_maps_into (h : S.GeneralPosition2 t C₀) (z : ι → ℤ) (T : Finset ι) (θ : ℝ) :
    (WittPolynomials.dualWeightLE S.p dep (PrimeFieldClosure2 S.p) (WittPolynomials.indicatorWeight2 T) (θ - 3 * Fintype.card
        (WittPolynomials.CoordIndex dep) * S.P.Δ)).map
      (LinearMap.mulLeft (PrimeFieldClosure2 S.p) (S.h.e z)) ≤ polysMappingInto S t (S.m.lift (S.translatedThresholdSub z T θ)) := by
  rw [Submodule.map_le_iff_le_comap]
  refine restrict_support_le_of_monomials fun a ha => Submodule.mem_comap.2 ?_
  obtain ⟨J, hIndexJ, hJSpec⟩ := S.h.lift.point z
  refine (mem_polysMappingInto_iff S).2 ?_
  rw [LinearMap.mulLeft_apply, map_mul, ← sub_add_cancel (S.h.ϱ (S.h.e z)) (_ * J), add_mul]
  exact (Sub.mapEnd_add_le _ _ _).trans (sup_le ((Sub.mapEnd_mul _ _ _).le.trans
    ((graded_piece_map_le hJSpec _).trans (S.m.mono le_sup_right)))
    ((graded_map_le_of_low_weight h (fun β => z β.1.1) T ha hIndexJ).trans (lift_le_lift_inf_sup _)))

theorem measurable_set_ratio_ge {B : Type} [Fintype B] (s t : B → ℝ≥0) (c : ℝ) :
    MeasurableSet {ω : logT B | c ≤ ratio_scalar_descends s t ω} := by
  exact measurableSet_le measurable_const (measurable_weightedSum s t)

theorem high_weight_le_maps_into (h : S.GeneralPosition2 t C₀) (ω : ι → ℝ≥0) (γ : ℝ) :
    WittPolynomials.dualWeightGE S.p dep (PrimeFieldClosure2 S.p) (fun l => ω l) γ ≤ polysMappingInto S t (S.m.lift (S.weightedThresholdSub ω γ)) := by
  refine restrict_support_le_of_monomials fun a ha => (S.rho_monomial_map_le_weight_blocks a t).trans (S.m.a.G.scheme_sub_le_sum_pair fun d hd => ?_)
  obtain ⟨s, hs, hd⟩ := hd
  refine (S.m.singleton_le_lift_cell d).trans ((lift_le_lift_inf_sup _).trans (S.m.mono (sup_le_sup_right (inf_le_inf_left
      _ ?_) _)))
  rw [S.X.zero_eq_cell]
  have hy := S.P.measurable_y (B := WittPolynomials.CoordIndex dep)
  refine S.X.C.cell_mono_ae (S.P.measurableSet_truncated_strip.inter (by measurability)) (measurable_set_ratio_ge _ _
      _) (Filter.Eventually.of_forall fun x hx => ?_)
  obtain ⟨⟨hWitness, -⟩, hy⟩ := hx
  have ha : γ ≤ _ := ha
  rw [← hs, weighted_degree_eq_sum] at ha
  show γ ≤ ∑ β, _
  refine ha.trans (Finset.sum_le_sum fun β _ => ?_)
  have h1 := (relative_gain_bounds_of_mem h hd β).1
  have h2 := (abs_le.1 (hy β)).1
  have h3 := (hWitness β).1
  simp only [Orthogonal2.y, lowerUnit] at h2 h3
  simp only [Pi.zero_apply, NNReal.coe_zero, zero_mul, zero_add]
  exact mul_le_mul_of_nonneg_left (by linarith [S.eight_le_delta]) (NNReal.coe_nonneg _)

end AuxiliaryTheory.CoordinateModels.AuxiliaryEstimate.WeightedRegionComparison
