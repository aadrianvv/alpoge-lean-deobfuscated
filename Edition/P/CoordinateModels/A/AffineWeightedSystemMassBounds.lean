/- Reading edition
Derives positivity and size bounds for affine weighted system parameters, relates relative
mass to a simplex volume, and proves graded shift symmetry facts for monomial actions and
the kernel subspace.
-/

module

public import P.CoordinateModels.A.AffineWeightedSystemSetup
public import P.CoordinateModels.F.FloorBoxGradingOnIntervalQuotients
public import P.CoordinateModels.G.GaloisImageLiftInput
public import P.CoordinateModels.W.WittExponentialsAndCoefficientSpans
public import P.CoordinateModels.W.WeightedCountsAndTruncatedDualRanks
import P.CoordinateModels.C.CommutingPolynomialEvaluation
import P.CoordinateModels.S.SetProjectionsAndStageSpaces

@[expose] public section

open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.CoordinateModels.AuxiliaryEstimate
open FiniteRankModel SubmoduleModel

variable {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ}

theorem nonempty_witt_lift_of_degree_cutoff {p : ℕ} [Fact p.Prime] {A : Type} [Ring A] [Algebra (PrimeFieldClosure2 p) A]
    {T : WittPolynomials.WittMultiIndex (WittPolynomials.slotLengths dep) →₀ A} {D : ℕ}
    (h : WittPolynomials.IsWittRepresentation p (PrimeFieldClosure2 p) T)
    (hCut3 : ∀ I (β : WittPolynomials.CoordIndex dep),
      p ^ (D + β.1.2 + 1) ≤ WittPolynomials.slotDegree p I β → T I = 0) {N : ℝ}
    (hN : N ≤ p) : Nonempty (WittLiftWithBasis p T D N) := by
  obtain ⟨π, e, hd, hl⟩ := WittPolynomials.galois_image_input_of_components p dep (PrimeFieldClosure2 p)
  obtain ⟨ϱ, ν, hL⟩ := hl A D T h hCut3
  obtain ⟨μ, hμ⟩ := CommutingPolynomialEvaluation.exists_alg_hom_of_commute (K := PrimeFieldClosure2 p) ν fun β γ =>
    CommutingPolynomialEvaluation.graded_pieces_commute h (hL.center_mem β) (hL.center_mem γ)
  obtain ⟨b, hb⟩ := CommutingPolynomialEvaluation.exists_pair_det_eq_vanishingProduct (π N) {a | WittPolynomials.dualIndexWeight p 1 a < N}
    (hd.surj N hN) (by
      rw [hd.ker N hN, WittPolynomials.dualWeightGE]
      congr 1
      ext a
      simp [not_lt])
  exact ⟨⟨π, e, ϱ, μ, hd, (funext hμ : (fun β => μ (MvPolynomial.X β)) = ν) ▸ hL, b, hb⟩⟩
theorem AsympMonotone.cut2 {B : Type} [Fintype B] [DecidableEq B] {p : ℕ} [Fact p.Prime] {j : B → ℕ}
    {Ω : FiniteRankModel.{0} (PrimeFieldClosure2 p)} {κ : ℝ}
    {X : GeometricPoint2 p Ω j κ} {P : Orthogonal2} {D : ℕ} (m : AsympMonotone X P D) (h : P.R + P.Δ + 3 ≤ p)
    (I : WittPolynomials.WittMultiIndex (slotLengths j)) (β : B)
    (hI : p ^ (D + j β + 1) ≤ WittPolynomials.slotDegree p I β) : m.a.T I = 0 := by
  refine CommutingPolynomialEvaluation.eq_zero_of_mul_proj_eq_zero m.a.G fun d => ?_
  by_cases hNonzero : m.a.G.π (d + WittPolynomials.slotDegree p I) = 0
  · rw [m.a.shiftDegree I d, hNonzero, zero_mul]
  have h1 := m.top _ hNonzero β
  have hp : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
  rw [relativeDimensionGain, div_le_iff₀ (pow_pos hp _)] at h1
  have h2 : (p : ℝ) ^ (D + j β + 1) ≤ (d + WittPolynomials.slotDegree p I) β := by
    exact_mod_cast hI.trans (Nat.le_add_left _ _)
  rw [pow_succ] at h2
  nlinarith [pow_pos hp (D + j β)]
namespace AffineWeightedSystem
variable (S : AffineWeightedSystem dep)
abbrev relativeDimensionGain (d : WittPolynomials.CoordIndex dep → ℕ) (β : WittPolynomials.CoordIndex dep) : ℝ :=
  AuxiliaryEstimate.relativeDimensionGain S.p (coordLevel dep) S.linearSubstitution d β

private theorem epsilon_le_one_hundredth : S.P.ε ≤ 1 / 100 := by
  have h0 : (0 : ℝ) ≤ Fintype.card (WittPolynomials.CoordIndex dep) := Nat.cast_nonneg _
  nlinarith [S.ok.scaled_card_mul_epsilon_le_one, S.ok.ε_pos, mul_nonneg h0 S.ok.ε_pos.le]
private theorem delta_pos : 0 < S.P.Δ := by
  by_contra h
  nlinarith [S.ok.hundred_le_lam, S.ok.ε_pos]
private theorem prime_cast_pos : (0 : ℝ) < S.p := Nat.cast_pos.2 S.hp.out.pos
theorem N_pos : 0 < S.P.N := by
  by_contra h
  nlinarith [S.ok.delta_eq_eps_mul_N, S.delta_pos, S.ok.ε_pos]
theorem eight_le_delta : 8 ≤ S.P.Δ := by nlinarith [S.ok.hundred_le_lam, S.epsilon_le_one_hundredth, S.delta_pos]
theorem size_le_prime : S.P.N ≤ S.p := by linarith [S.ok.five_mul_N_le_R, S.cut, S.N_pos, S.delta_pos]
theorem degreeScale_pos : 0 < S.degreeScale := Finset.prod_pos fun _ _ => pow_pos S.prime_cast_pos _
theorem baseKernel_le_exceptional : S.X.baseKernel S.P ≤ S.X.CoordPolynomial S.P := by
  refine S.X.C.cell_mono_ae (S.P.measurableSet_lower_region.diff S.P.measurableSet_truncated_strip) S.P.measurableSet_boundary_region
    (HasSubset.Subset.eventuallyLE ?_)
  rintro ω ⟨hM, hg⟩
  refine ⟨hM, ?_⟩
  by_cases hWitness : ∃ β, S.P.A + S.P.Δ ≤ lowerUnit ω β
  · exact Or.inl hWitness
  push_neg at hWitness
  obtain ⟨β, hβ⟩ := not_forall.1 fun (h' : ∀ β, 0 ≤ (ω β).2 ∧ (ω β).2 < S.P.R) =>
    hg ⟨fun β => ⟨(hM β).1, hWitness β⟩, h'⟩
  have := Finset.single_le_sum (fun γ _ => (hM γ).2) (Finset.mem_univ β)
  exact Or.inr (show S.P.N ≤ ∑ γ, (ω γ).2 by
    linarith [not_lt.1 (not_and.1 hβ (hM β).2), S.ok.five_mul_N_le_R, S.N_pos])
theorem exceptional_le_main : S.X.CoordPolynomial S.P ≤ S.X.M S.P :=
  S.X.C.cell_mono_ae S.P.measurableSet_boundary_region S.P.measurableSet_lower_region
    (HasSubset.Subset.eventuallyLE Set.inter_subset_left)
private theorem region_diff_eq_simplex_slice :
    S.P.admissibleRegion \ S.P.exceptionalRegion = S.P.secondCoordSlice (simplex (WittPolynomials.CoordIndex dep) S.P.N) := by
  ext ω
  simp [Orthogonal2.admissibleRegion, Orthogonal2.exceptionalRegion, Orthogonal2.secondCoordSlice, Orthogonal2.sumStrip, simplex, weightedSimplex, forall_and]
  tauto
private theorem measurableSet_simplex : MeasurableSet (simplex (WittPolynomials.CoordIndex dep) S.P.N) := by
  simp only [simplex, weightedSimplex, Set.setOf_and, Set.setOf_forall]
  refine (MeasurableSet.iInter fun β => measurableSet_le measurable_const
    (measurable_pi_apply β)).inter ((measurableSet_lt (by fun_prop) measurable_const).inter
      (measurableSet_le (by fun_prop) measurable_const))
theorem relativeMass_eq_simplex_measure : S.X.relativeMass S.P =
    (coordinateFamily (coordLevel dep) S.κ).real (S.P.secondCoordSlice (simplex (WittPolynomials.CoordIndex dep) S.P.N)) := by
  have hO := S.P.measurableSet_boundary_region (B := WittPolynomials.CoordIndex dep)
  have hM := S.P.measurableSet_lower_region (B := WittPolynomials.CoordIndex dep)
  have hsub : (S.P.exceptionalRegion : Set (logT (WittPolynomials.CoordIndex dep))) ⊆ S.P.admissibleRegion := Set.inter_subset_left
  rw [GeometricPoint2.relativeMass, ValuedLattice.rel, GeometricPoint2.M, GeometricPoint2.CoordPolynomial, ← S.X.C.cellInter _ _ hM hO, Set.inter_eq_right.2 hsub,
    S.X.C.valCell _ hM, S.X.C.valCell _ hO, ← measureReal_sdiff hsub hO, region_diff_eq_simplex_slice, S.X.law]
private theorem simplex_coord_bounds {x : WittPolynomials.CoordIndex dep → ℝ}
    (hx : x ∈ simplex (WittPolynomials.CoordIndex dep) S.P.N) (β) : 0 ≤ x β ∧ x β ≤ 4 * S.P.N :=
  ⟨hx.1 β, by
    linarith [Finset.single_le_sum (fun γ _ => hx.1 γ) (Finset.mem_univ β), hx.2.1, S.N_pos]⟩
theorem relativeMass_simplex_error : |S.X.relativeMass S.P - S.P.r * volume.real (simplex (WittPolynomials.CoordIndex dep) S.P.N)| ≤
    10 * Fintype.card (WittPolynomials.CoordIndex dep) * S.P.ε *
      (S.P.r * volume.real (simplex (WittPolynomials.CoordIndex dep) S.P.N)) := by
  rw [S.relativeMass_eq_simplex_measure]
  exact S.ok.hBoxMeasLo _ S.measurableSet_simplex fun x hx => S.simplex_coord_bounds hx
private theorem rank_mul_delta_pow_card_le :
    S.P.r * S.P.Δ ^ Fintype.card (WittPolynomials.CoordIndex dep) ≤ 2 * S.X.relativeMass S.P := by
  have h0 : (0 : ℝ) ≤ Fintype.card (WittPolynomials.CoordIndex dep) := Nat.cast_nonneg _
  have hb : (Fintype.card (WittPolynomials.CoordIndex dep) : ℝ) * S.P.Δ < S.P.N := by
    rw [S.ok.delta_eq_eps_mul_N]
    nlinarith [S.ok.scaled_card_mul_epsilon_le_one, S.ok.ε_pos, S.N_pos, mul_nonneg h0 S.ok.ε_pos.le]
  have hG : Set.pi Set.univ (fun _ => Set.Ico (0 : ℝ) S.P.Δ) ⊆
      simplex (WittPolynomials.CoordIndex dep) S.P.N := fun x hx => by
    simp at hx
    refine ⟨fun β => (hx β).1, ?_, by simp⟩
    have := Finset.sum_le_sum fun β (_ : β ∈ Finset.univ) => (hx β).2.le
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at this
    linarith
  have hWitness : volume.real (Set.pi Set.univ fun _ : WittPolynomials.CoordIndex dep => Set.Ico (0 : ℝ) S.P.Δ) =
      S.P.Δ ^ Fintype.card (WittPolynomials.CoordIndex dep) := by
    rw [measureReal_def, Real.volume_pi_Ico_toReal fun _ => S.delta_pos.le]
    simp
  have h := (abs_le.1 (S.ok.hBoxMeasLo _ (MeasurableSet.univ_pi fun _ => measurableSet_Ico)
    fun x hx => S.simplex_coord_bounds (hG hx))).1
  rw [hWitness] at h
  have hm : (coordinateFamily (coordLevel dep) S.κ).real (S.P.secondCoordSlice (Set.pi Set.univ fun _ => Set.Ico (0 : ℝ) S.P.Δ)) ≤
      S.X.relativeMass S.P := by
    rw [S.relativeMass_eq_simplex_measure]
    exact measureReal_mono (Set.inter_subset_inter_right _ fun ω h => hG h)
  nlinarith [S.ok.scaled_card_mul_epsilon_le_one, S.ok.ε_pos, mul_nonneg h0 S.ok.ε_pos.le,
    mul_pos S.ok.r_pos (pow_pos S.delta_pos (Fintype.card (WittPolynomials.CoordIndex dep)))]
theorem relativeMass_pos : 0 < S.X.relativeMass S.P := by
  linarith [S.rank_mul_delta_pow_card_le,
    mul_pos S.ok.r_pos (pow_pos S.delta_pos (Fintype.card (WittPolynomials.CoordIndex dep)))]
theorem box_mass_le_twice_relativeMass : S.P.r * S.P.Δ ^ Fintype.card (WittPolynomials.CoordIndex dep) ≤ 2 * S.X.relativeMass S.P :=
  S.rank_mul_delta_pow_card_le
theorem mem_degreeBlock_iff_scaledDegree {t d : WittPolynomials.CoordIndex dep → ℕ} : d ∈ S.degreeBlock t ↔
    ∀ β, t β / (S.p : ℝ) ^ β.1.2 ≤ S.relativeDimensionGain d β ∧ S.relativeDimensionGain d β < (t β + 1) / (S.p : ℝ) ^ β.1.2 := by
  simp only [degreeBlock, Set.mem_setOf_eq, relativeDimensionGain, AuxiliaryEstimate.relativeDimensionGain]
  refine forall_congr' fun β => ?_
  have hr : (0 : ℝ) < (S.p : ℝ) ^ β.1.2 := pow_pos S.prime_cast_pos _
  rw [← Nat.floor_div_eq_div (K := ℝ), Nat.floor_eq_iff (by positivity), pow_add, ← div_div,
    div_le_div_iff_of_pos_right hr, div_lt_div_iff_of_pos_right hr]
  push_cast
  exact Iff.rfl
theorem add_scaled_mem_degreeBlock_iff {t d : WittPolynomials.CoordIndex dep → ℕ} (s : WittPolynomials.CoordIndex dep → ℕ) :
    d + S.p ^ S.linearSubstitution • s ∈ S.degreeBlock (t + s) ↔ d ∈ S.degreeBlock t := by
  simp [degreeBlock, Nat.add_mul_div_left _ _ (pow_pos S.hp.out.pos S.linearSubstitution)]
theorem high_degrees_le_lift_exceptional : S.m.a.G.sub2 {d | S.P.N + Fintype.card (WittPolynomials.CoordIndex dep) * (S.P.Δ + 2) ≤
      ∑ β, S.relativeDimensionGain d β} ≤ S.m.lift (S.X.CoordPolynomial S.P) := by
  refine S.m.a.G.scheme_sub_le_sum_pair fun d hd => (S.m.singleton_le_lift_cell d).trans (S.m.mono (S.X.C.cell_mono_ae
    (S.P.measurableSet_truncated_strip.inter ?_) S.P.measurableSet_boundary_region (HasSubset.Subset.eventuallyLE ?_)))
  · simp only [Orthogonal2.y, Set.setOf_forall]
    exact .iInter fun β => measurableSet_le (by fun_prop) measurable_const
  rintro ω ⟨⟨hWitness, hx⟩, hy⟩
  simp only [Orthogonal2.y, Orthogonal2.sumStrip, lowerUnit, abs_le, Set.mem_setOf_eq] at hWitness hy
  refine ⟨fun β => ⟨(hWitness β).1, (hx β).1⟩, Or.inr (show S.P.N ≤ _ from ?_)⟩
  have := Finset.sum_le_sum fun β (_ : β ∈ Finset.univ) => show
    AuxiliaryEstimate.relativeDimensionGain S.p (coordLevel dep) S.linearSubstitution d β ≤ (ω β).2 + (S.P.Δ + 2) by linarith [(hWitness β).1, (hy β).1]
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at this
  have hd' : _ ≤ ∑ β, AuxiliaryEstimate.relativeDimensionGain S.p (coordLevel dep) S.linearSubstitution d β := hd
  linarith
theorem lift_exceptional_le_high_degrees : S.m.lift (S.X.CoordPolynomial S.P) ≤
    S.m.a.G.sub2 {d | S.P.N - 2 * Fintype.card (WittPolynomials.CoordIndex dep) ≤ ∑ β, S.relativeDimensionGain d β} := by
  refine (S.m.lift_cell_le_sub _ S.P.measurableSet_boundary_region).trans
    (S.m.a.G.sub_mono_on_support fun d ⟨ω, ⟨⟨_, hOmegaCond⟩, hWitness, _⟩, hy⟩ _ => ?_)
  simp only [Orthogonal2.y, Orthogonal2.sumStrip, lowerUnit, abs_le, Set.mem_setOf_eq] at hWitness hy
  have := Finset.sum_le_sum fun β (_ : β ∈ Finset.univ) => show
    (ω β).2 ≤ AuxiliaryEstimate.relativeDimensionGain S.p (coordLevel dep) S.linearSubstitution d β + 2 by linarith [(hWitness β).2, (hy β).2]
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at this
  rcases hOmegaCond with ⟨β, hβ⟩ | h
  · exact absurd (hWitness β).2 (not_lt.2 hβ)
  · show _ ≤ ∑ β, AuxiliaryEstimate.relativeDimensionGain S.p (coordLevel dep) S.linearSubstitution d β
    have h' : S.P.N ≤ ∑ β, (ω β).2 := h
    linarith

variable {S}
theorem HasLabelSymmetry.mul {s s' : WittPolynomials.CoordIndex dep → ℕ} {f g} (h : S.HasLabelSymmetry s f) (h' : S.HasLabelSymmetry s' g) :
    S.HasLabelSymmetry (s + s') (f * g) := fun d => by
  rw [mul_assoc, h' d, ← mul_assoc, h, smul_add, add_comm (S.p ^ S.linearSubstitution • s), add_assoc, mul_assoc]
theorem HasLabelSymmetry.leadingCoefficientSpace {s : WittPolynomials.CoordIndex dep → ℕ} {f} (h : S.HasLabelSymmetry s f)
    (t : WittPolynomials.CoordIndex dep → ℕ) :
    (S.leadingCoefficientSpace t).mapEnd f ≤ S.leadingCoefficientSpace (t + s) :=
  CommutingPolynomialEvaluation.map_sub_le_of_maps_to S.m.a.G h fun _ hi => (S.add_scaled_mem_degreeBlock_iff s).2 hi
theorem shift_of_mem_coefficient_space {s : WittPolynomials.WittMultiIndex dep} {f}
    (h : f ∈ WittPolynomials.scaledGradedPiece S.p (PrimeFieldClosure2 S.p) S.linearSubstitution S.m.a.T s) : S.HasLabelSymmetry s f := by
  refine Submodule.span_induction (fun x ⟨I, hI, e⟩ d => e ▸ (S.m.a.shiftDegree I d).trans
    (congrArg (fun x => S.m.a.G.π x * S.m.a.T I) (funext fun β => congrArg (d β + ·) (hI β))))
    (fun d => by simp) (fun x y _ _ hx hy d => by rw [add_mul, mul_add, hx, hy])
    (fun c x _ hx d => by rw [smul_mul_assoc, hx, mul_smul_comm]) h
private theorem one_has_zero_shift : S.HasLabelSymmetry 0 1 := fun d => by simp
private theorem HasLabelSymmetry.pow {s : WittPolynomials.CoordIndex dep → ℕ} {f} (h : S.HasLabelSymmetry s f) (n : ℕ) :
    S.HasLabelSymmetry (n • s) (f ^ n) := by
  induction n with
  | zero => rw [zero_smul, pow_zero]; exact one_has_zero_shift
  | succ n ih => rw [succ_nsmul, pow_succ]; exact ih.mul h
private theorem HasLabelSymmetry.block_eq_zero_of_shift_ne {s a : WittPolynomials.CoordIndex dep → ℕ} {f} (h : S.HasLabelSymmetry s f) (hNonzero : s ≠ a)
    (t : WittPolynomials.CoordIndex dep → ℕ) :
    S.m.a.G.prob (S.degreeBlock (t + a)) * f * S.m.a.G.prob (S.degreeBlock t) = 0 :=
  CommutingPolynomialEvaluation.set_proj_mul_eq_zero_of_maps_out S.m.a.G h fun _ hi hi' =>
    hNonzero (add_left_cancel (funext fun β => (((S.add_scaled_mem_degreeBlock_iff s).2 hi) β).symm.trans (hi' β)))
variable (S)
theorem mu_monomial_has_shift (a : WittPolynomials.WittMultiIndex dep) : S.HasLabelSymmetry a (S.h.μ (MvPolynomial.monomial a 1)) := by
  induction a using Finsupp.induction_linear with
  | zero =>
    rw [← MvPolynomial.C_apply, MvPolynomial.C_1, map_one, Finsupp.coe_zero]
    exact one_has_zero_shift
  | add f g hf hg =>
    rw [← one_mul (1 : PrimeFieldClosure2 S.p), ← MvPolynomial.monomial_mul_monomial, map_mul, Finsupp.coe_add]
    exact hf.mul hg
  | single β n =>
    rw [← MvPolynomial.X_pow_eq_monomial, map_pow, ← Finsupp.smul_single_one, Finsupp.coe_smul]
    exact (shift_of_mem_coefficient_space (S.h.lift.center_mem β)).pow n
theorem graded_piece_shift_bound {Q : (WittPolynomials.CoordIndex dep → ℕ) → Prop} {f}
    (h : f ∈ WittPolynomials.gradedPiece S.p (PrimeFieldClosure2 S.p) (dep := WittPolynomials.slotLengths dep) S.m.a.T Q)
    (H : Set (WittPolynomials.CoordIndex dep → ℕ)) :
    (S.m.a.G.sub2 H).mapEnd f ≤ S.m.a.G.sub2 {d | ∃ d' ∈ H, ∃ w, Q w ∧ d = d' + w} := by
  show f ∈ CommutingPolynomialEvaluation.transporterSpace _ _
  refine Submodule.span_le.2 ?_ h
  rintro _ ⟨I, hI, rfl⟩
  exact CommutingPolynomialEvaluation.map_sub_le_of_maps_to S.m.a.G (S.m.a.shiftDegree I) fun d hd => ⟨d, hd, _, hI, rfl⟩
private theorem lead (a : WittPolynomials.WittMultiIndex dep) {U : Submodule (PrimeFieldClosure2 S.p) S.m.N.toSubmoduleModel.endomorphismAlgebra}
    (hU : ∀ s : WittPolynomials.WittMultiIndex dep,
      (∀ ω, WittPolynomials.dualIndexWeight S.p ω s = WittPolynomials.dualIndexWeight S.p ω a) →
      WittPolynomials.affineHeight2 S.p a < WittPolynomials.affineHeight2 S.p s → ∀ f, S.HasLabelSymmetry s f → f ∈ U) :
    S.h.ϱ (MvPolynomial.monomial a 1) - S.h.μ (MvPolynomial.monomial a 1) ∈ U := by
  have h := S.h.lift.lead a Finset.univ.toList (Finset.nodup_toList _)
    fun β => Finset.mem_toList.2 (Finset.mem_univ β)
  beta_reduce at h
  rw [← CommutingPolynomialEvaluation.alg_hom_monomial_eq_prod] at h
  refine (iSup₂_le ?_ : _ ≤ U) h
  intro s hs f hf
  exact hU s (CommutingPolynomialEvaluation.weighted_degree_eq_of_single_eq hs.1) hs.2 f (shift_of_mem_coefficient_space hf)
theorem rho_monomial_map_le_weight_blocks (a : WittPolynomials.WittMultiIndex dep) (t : WittPolynomials.CoordIndex dep → ℕ) :
    (S.leadingCoefficientSpace t).mapEnd (S.h.ϱ (MvPolynomial.monomial a 1)) ≤
    S.m.a.G.sub2 {d | ∃ s : WittPolynomials.WittMultiIndex dep,
      (∀ ω, WittPolynomials.dualIndexWeight S.p ω s = WittPolynomials.dualIndexWeight S.p ω a) ∧ d ∈ S.degreeBlock (t + s)} := by
  show S.h.ϱ _ ∈ CommutingPolynomialEvaluation.transporterSpace (S.leadingCoefficientSpace t) _
  rw [← sub_add_cancel (S.h.ϱ _) (S.h.μ (MvPolynomial.monomial a 1))]
  refine add_mem (S.lead a fun s hs _ f hf => ?_) ?_
  · exact (hf.leadingCoefficientSpace t).trans (S.m.a.G.sub_mono_on_support fun d hd _ => ⟨s, hs, hd⟩)
  · exact ((S.mu_monomial_has_shift a).leadingCoefficientSpace t).trans (S.m.a.G.sub_mono_on_support fun d hd _ => ⟨a, fun _ => rfl, hd⟩)
theorem rho_leading_block_eq_mu (a : WittPolynomials.WittMultiIndex dep) (t : WittPolynomials.CoordIndex dep → ℕ) :
    S.m.a.G.prob (S.degreeBlock (t + a)) * S.h.ϱ (MvPolynomial.monomial a 1) * S.m.a.G.prob (S.degreeBlock t) =
      S.h.μ (MvPolynomial.monomial a 1) * S.m.a.G.prob (S.degreeBlock t) := by
  have h := S.lead a (U := CommutingPolynomialEvaluation.stageSpace (S.m.a.G.prob (S.degreeBlock (t + a))) (S.m.a.G.prob (S.degreeBlock t)))
    fun s _ hh f hf => CommutingPolynomialEvaluation.mem_sandwich_kernel_iff.2 (hf.block_eq_zero_of_shift_ne (fun e =>
      hh.ne' (congrArg (WittPolynomials.affineHeight2 S.p) (DFunLike.coe_injective e))) t)
  rw [CommutingPolynomialEvaluation.mem_sandwich_kernel_iff, mul_sub, sub_mul, sub_eq_zero] at h
  rw [h]
  exact CommutingPolynomialEvaluation.set_proj_mul_set_proj_of_maps_to S.m.a.G (S.mu_monomial_has_shift a) fun _ hi => (S.add_scaled_mem_degreeBlock_iff a).2 hi
theorem rho_block_zero_of_ne_height_le {a a' : WittPolynomials.WittMultiIndex dep} (hNonzero : a' ≠ a)
    (h : WittPolynomials.affineHeight2 S.p a ≤ WittPolynomials.affineHeight2 S.p a') (t : WittPolynomials.CoordIndex dep → ℕ) :
    S.m.a.G.prob (S.degreeBlock (t + a)) * S.h.ϱ (MvPolynomial.monomial a' 1) * S.m.a.G.prob (S.degreeBlock t) = 0 := by
  show S.h.ϱ _ ∈ CommutingPolynomialEvaluation.stageSpace _ _
  rw [← sub_add_cancel (S.h.ϱ _) (S.h.μ (MvPolynomial.monomial a' 1))]
  exact add_mem (S.lead a' fun s _ hh f hf => hf.block_eq_zero_of_shift_ne (fun e => (h.trans_lt hh).ne'
    (congrArg (WittPolynomials.affineHeight2 S.p) (DFunLike.coe_injective e))) t)
    ((S.mu_monomial_has_shift a').block_eq_zero_of_shift_ne (fun e => hNonzero (DFunLike.coe_injective e)) t)
private def top : WittPolynomials.WittMultiIndex dep :=
  Finsupp.equivFunOnFinite.symm fun β => S.p ^ β.1.2 * S.sizeCeiling
private theorem kernel_eq_comap_top_monomial : S.nsmul_eq_zero_of_mem_kernel = Sub.comapEnd (S.h.μ (MvPolynomial.monomial S.top 1)) ⊥ := by
  rw [AffineWeightedSystem.nsmul_eq_zero_of_mem_kernel, MvPolynomial.monomial_eq, MvPolynomial.C_1, one_mul,
    Finsupp.prod_fintype _ _ fun _ => pow_zero _]
  simp only [AffineWeightedSystem.top, Finsupp.coe_equivFunOnFinite_symm]
theorem mu_monomial_kernel_le_top_kernel {a : WittPolynomials.WittMultiIndex dep} (h : ∀ β, a β ≤ S.p ^ β.1.2 * S.sizeCeiling) :
    Sub.comapEnd (S.h.μ (MvPolynomial.monomial a 1)) ⊥ ≤ S.nsmul_eq_zero_of_mem_kernel := by
  have hTopMonomialEq : MvPolynomial.monomial S.top (1 : PrimeFieldClosure2 S.p) =
      MvPolynomial.monomial (S.top - a) 1 * MvPolynomial.monomial a 1 := by
    rw [MvPolynomial.monomial_mul_monomial, one_mul, tsub_add_cancel_of_le]
    exact fun β => by simpa [AffineWeightedSystem.top] using h β
  rw [S.kernel_eq_comap_top_monomial, hTopMonomialEq, map_mul, ← Sub.gc_mapEnd_comapEnd, Sub.mapEnd_mul]
  exact ((Sub.gc_mapEnd_comapEnd _).monotone_l ((Sub.gc_mapEnd_comapEnd _).l_u_le ⊥)).trans (Sub.gc_mapEnd_comapEnd _).l_bot.le
theorem kernel_graded_of_intertwining : S.m.a.G.weightedCoeffBound S.nsmul_eq_zero_of_mem_kernel :=
  S.kernel_eq_comap_top_monomial ▸ S.m.a.G.kernel_graded_of_intertwining (S.mu_monomial_has_shift S.top)
end AffineWeightedSystem

end AuxiliaryTheory.CoordinateModels.AuxiliaryEstimate
