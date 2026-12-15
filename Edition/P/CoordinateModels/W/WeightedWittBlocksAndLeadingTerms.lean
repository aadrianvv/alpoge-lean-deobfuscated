/- Reading edition
Bounds Gaussian relative mass and lifted exceptional degrees, then uses graded shifts to
isolate leading monomial blocks and control their kernels.
-/

module

public import P.CoordinateModels.A.AffineWeightedWittSystemData
public import P.CoordinateModels.G.GaussianIntervalGradingAndLift
public import P.CoordinateModels.G.GaloisImageLiftExistence
public import P.CoordinateModels.W.WittExponentialCoefficientIdentities
public import P.CoordinateModels.W.WeightedMonomialCountsAndDualDimensions
import P.CoordinateModels.P.PolynomialEvaluationInCommutingAlgebras
import P.CoordinateModels.P.ProjectorFamilyTransport

@[expose] public section

open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.CoordinateModels.AuxiliaryEstimate
open FiniteRankModel SubmoduleModel

variable {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ}

theorem nonempty_witt_lift_of_degree_cutoff {p : ℕ} [Fact p.Prime] {A : Type} [Ring A] [Algebra (PrimeFieldClosure2 p) A] {T : WittPolynomials.WittMultiIndex (WittPolynomials.slotLengths dep) →₀ A} {D : ℕ}
    (h : WittPolynomials.IsWittRepresentation p (PrimeFieldClosure2 p) T) (hCut3 : ∀ I (β : WittPolynomials.CoordIndex dep), p ^ (D + β.1.2 + 1) ≤ WittPolynomials.slotDegree p I β → T I = 0) {N : ℝ}
    (hN : N ≤ p) : Nonempty (WittLiftWithBasis p T D N) := by
  obtain ⟨π, e, hd, hl⟩ := WittPolynomials.galois_image_input_of_components p dep (PrimeFieldClosure2 p)
  obtain ⟨ϱ, ν, hν⟩ := hl A D T h hCut3
  obtain ⟨μ, hμ⟩ := CommutingPolynomialEvaluation.exists_alg_hom_of_commute (K := PrimeFieldClosure2 p) ν fun β β' => CommutingPolynomialEvaluation.graded_pieces_commute h (hν.center_mem β) (hν.center_mem β')
  obtain ⟨b, hb⟩ := CommutingPolynomialEvaluation.exists_pair_det_eq_vanishingProduct (π N) {a | WittPolynomials.dualIndexWeight p 1 a < N} (hd.surj N hN)
    ((hd.ker N hN).trans (congrArg (MvPolynomial.restrictSupport _) (Set.ext fun a => (not_lt (b := N)).symm)))
  exact ⟨⟨π, e, ϱ, μ, hd, (funext hμ).symm ▸ hν, b, hb⟩⟩

theorem AsympMonotone.cut2 {B : Type} [Fintype B] [DecidableEq B] {p : ℕ} [Fact p.Prime] {j : B → ℕ} {Ω : FiniteRankModel.{0} (PrimeFieldClosure2 p)} {κ : ℝ}
    {X : GeometricPoint2 p Ω j κ} {P : Orthogonal2} {D : ℕ} (m : AsympMonotone X P D) (h : P.R + P.Δ + 3 ≤ p) (I : WittPolynomials.WittMultiIndex (slotLengths j)) (β : B)
    (hI : p ^ (D + j β + 1) ≤ WittPolynomials.slotDegree p I β) : m.a.T I = 0 := by
  refine CommutingPolynomialEvaluation.eq_zero_of_mul_proj_eq_zero m.a.G fun d => ?_
  have hp : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
  have zero : m.a.G.π (d + WittPolynomials.slotDegree p I) = 0 := by
    by_contra hNonzero
    have top := m.top _ hNonzero β
    have low : (p : ℝ) ^ (D + j β + 1) ≤ ((d + WittPolynomials.slotDegree p I) β : ℕ) := by exact_mod_cast hI.trans (Nat.le_add_left _ _)
    rw [relativeDimensionGain, div_le_iff₀ (by positivity)] at top
    rw [pow_succ'] at low
    have := le_of_mul_le_mul_right (low.trans top) (by positivity)
    linarith
  rw [m.a.shiftDegree, zero, zero_mul]

namespace AffineWeightedSystem
variable (S : AffineWeightedSystem dep)
abbrev relativeDimensionGain (d : WittPolynomials.CoordIndex dep → ℕ) (β : WittPolynomials.CoordIndex dep) : ℝ := AuxiliaryEstimate.relativeDimensionGain S.p (coordLevel dep) S.linearSubstitution d β

private theorem epsilon_le_one_hundredth : S.P.ε ≤ 1 / 100 := by
  have h : (0 : ℝ) ≤ Fintype.card (WittPolynomials.CoordIndex dep) * S.P.ε := mul_nonneg (Nat.cast_nonneg _) S.ok.ε_pos.le
  linarith [S.ok.scaled_card_mul_epsilon_le_one]
private theorem delta_pos : 0 < S.P.Δ := pos_of_mul_pos_left (by linarith [S.ok.hundred_le_lam]) S.ok.ε_pos.le
private theorem prime_cast_pos : (0 : ℝ) < S.p := Nat.cast_pos.2 S.hp.out.pos
theorem N_pos : 0 < S.P.N := pos_of_mul_pos_left (by linarith [S.ok.delta_eq_eps_mul_N, S.delta_pos]) S.ok.ε_pos.le
theorem eight_le_delta : 8 ≤ S.P.Δ := by nlinarith [S.ok.hundred_le_lam, S.epsilon_le_one_hundredth, S.delta_pos]
theorem size_le_prime : S.P.N ≤ S.p := by linarith [S.ok.five_mul_N_le_R, S.cut, S.delta_pos, S.N_pos]
theorem degreeScale_pos : 0 < S.degreeScale := Finset.prod_pos fun _ _ => pow_pos S.prime_cast_pos _

theorem baseKernel_le_exceptional : S.X.baseKernel S.P ≤ S.X.CoordPolynomial S.P := by
  refine S.X.C.cell_mono_ae (S.P.measurableSet_lower_region.diff S.P.measurableSet_truncated_strip) S.P.measurableSet_boundary_region
    (LE.le.eventuallySubset fun ω ⟨hM, hg⟩ => ⟨hM, ?_⟩)
  by_contra hO
  simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_exists, not_le] at hO
  refine hg ⟨fun β => ⟨(hM β).1, hO.1 β⟩, fun β => ⟨(hM β).2, ?_⟩⟩
  have := Finset.single_le_sum (f := fun β => (ω β).2) (fun β _ => (hM β).2) (Finset.mem_univ β)
  linarith [hO.2, S.ok.five_mul_N_le_R, S.N_pos]
theorem exceptional_le_main : S.X.CoordPolynomial S.P ≤ S.X.M S.P :=
  S.X.C.cell_mono_ae S.P.measurableSet_boundary_region S.P.measurableSet_lower_region Set.inter_subset_left.eventuallyLE
private theorem region_diff_eq_simplex_slice : S.P.admissibleRegion \ S.P.exceptionalRegion = S.P.secondCoordSlice (simplex (WittPolynomials.CoordIndex dep) S.P.N) := by
  ext ω
  simp only [Orthogonal2.exceptionalRegion, Orthogonal2.admissibleRegion, Orthogonal2.secondCoordSlice, Orthogonal2.sumStrip, simplex, weightedSimplex, Set.mem_sdiff, Set.mem_inter_iff, Set.mem_union,
    Set.mem_ofPred_eq, Pi.zero_apply, zero_mul, Finset.sum_const_zero, le_refl, and_true]
  constructor
  · rintro ⟨hM, hO⟩
    have hNoViolation := fun h => hO ⟨hM, h⟩
    exact ⟨fun β => ⟨(hM β).1, not_le.1 fun h => hNoViolation (.inl ⟨β, h⟩)⟩, fun β => (hM β).2, not_le.1 fun h => hNoViolation (.inr h)⟩
  · rintro ⟨hWitness, hx, hN⟩
    refine ⟨fun β => ⟨(hWitness β).1, hx β⟩, ?_⟩
    rintro ⟨-, ⟨β, h⟩ | h⟩
    · exact (hWitness β).2.not_ge h
    · exact hN.not_ge h
theorem relativeMass_eq_simplex_measure : S.X.relativeMass S.P = (coordinateFamily (coordLevel dep) S.κ).real (S.P.secondCoordSlice (simplex (WittPolynomials.CoordIndex dep) S.P.N)) := by
  rw [← S.region_diff_eq_simplex_slice, measureReal_sdiff (s₂ := S.P.exceptionalRegion) Set.inter_subset_left S.P.measurableSet_boundary_region, GeometricPoint2.relativeMass, ValuedLattice.rel,
    inf_eq_right.2 S.exceptional_le_main, GeometricPoint2.M, GeometricPoint2.CoordPolynomial, S.X.C.valCell _ S.P.measurableSet_lower_region,
    S.X.C.valCell _ S.P.measurableSet_boundary_region, S.X.law]
theorem relativeMass_simplex_error : |S.X.relativeMass S.P - S.P.r * volume.real (simplex (WittPolynomials.CoordIndex dep) S.P.N)| ≤
    10 * Fintype.card (WittPolynomials.CoordIndex dep) * S.P.ε * (S.P.r * volume.real (simplex (WittPolynomials.CoordIndex dep) S.P.N)) := by
  rw [S.relativeMass_eq_simplex_measure]
  refine S.ok.hBoxMeasLo _ (measurableSet_weightedSimplex _ _ _) fun x hx β => ⟨(weightedSimplex_coord_bounds _ _ _ x hx β).1, ?_⟩
  linarith [(weightedSimplex_coord_bounds _ _ _ x hx β).2, S.N_pos]
private theorem simplex_mass_le_twice_relativeMass : S.P.r * volume.real (simplex (WittPolynomials.CoordIndex dep) S.P.N) ≤ 2 * S.X.relativeMass S.P := by
  have h := (abs_le.1 S.relativeMass_simplex_error).1
  have hWitness := (mul_pos S.ok.r_pos (simplex_volume_pos (B := WittPolynomials.CoordIndex dep) S.N_pos)).le
  have hε : 10 * Fintype.card (WittPolynomials.CoordIndex dep) * S.P.ε ≤ 1 / 2 := by linarith [S.ok.scaled_card_mul_epsilon_le_one, S.ok.ε_pos]
  linarith [mul_le_mul_of_nonneg_right hε hWitness]
theorem relativeMass_pos : 0 < S.X.relativeMass S.P := by
  linarith [S.simplex_mass_le_twice_relativeMass, mul_pos S.ok.r_pos (simplex_volume_pos (B := WittPolynomials.CoordIndex dep) S.N_pos)]
theorem box_mass_le_twice_relativeMass : S.P.r * S.P.Δ ^ Fintype.card (WittPolynomials.CoordIndex dep) ≤ 2 * S.X.relativeMass S.P := by
  refine (mul_le_mul_of_nonneg_left (le_trans ?_ (simplex_volume_lower_bound S.N_pos)) S.ok.r_pos.le).trans S.simplex_mass_le_twice_relativeMass
  rcases Nat.eq_zero_or_pos (Fintype.card (WittPolynomials.CoordIndex dep)) with h | h
  · rw [h, pow_zero, pow_zero]
  · refine pow_le_pow_left₀ S.delta_pos.le ?_ _
    have hε : S.P.ε * Fintype.card (WittPolynomials.CoordIndex dep) ≤ 1 := by nlinarith [S.ok.scaled_card_mul_epsilon_le_one, S.ok.ε_pos, Nat.cast_pos (α := ℝ).2 h]
    rw [le_div_iff₀ (Nat.cast_pos.2 h), S.ok.delta_eq_eps_mul_N]
    nlinarith [S.N_pos]

theorem mem_degreeBlock_iff_scaledDegree {t d : WittPolynomials.CoordIndex dep → ℕ} : d ∈ S.degreeBlock t ↔
    ∀ β, t β / (S.p : ℝ) ^ β.1.2 ≤ S.relativeDimensionGain d β ∧ S.relativeDimensionGain d β < (t β + 1) / (S.p : ℝ) ^ β.1.2 := by
  refine forall_congr' fun β => ?_
  have hD : (0 : ℝ) < S.p ^ S.linearSubstitution := pow_pos S.prime_cast_pos _
  have hj : (0 : ℝ) < S.p ^ β.1.2 := pow_pos S.prime_cast_pos _
  have e : S.relativeDimensionGain d β = d β / S.p ^ S.linearSubstitution / S.p ^ β.1.2 := by rw [div_div, ← pow_add]; rfl
  rw [e, div_le_div_iff_of_pos_right hj, div_lt_div_iff_of_pos_right hj, le_div_iff₀ hD, div_lt_iff₀ hD]
  norm_cast
  rw [← Nat.le_div_iff_mul_le (pow_pos S.hp.out.pos _), ← Nat.div_lt_iff_lt_mul (pow_pos S.hp.out.pos _)]
  omega
theorem add_scaled_mem_degreeBlock_iff {t d : WittPolynomials.CoordIndex dep → ℕ} (s : WittPolynomials.CoordIndex dep → ℕ) : d + S.p ^ S.linearSubstitution • s ∈ S.degreeBlock (t + s) ↔ d ∈ S.degreeBlock t := by
  refine forall_congr' fun β => ?_
  rw [Pi.add_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Nat.add_mul_div_left _ _ (pow_pos S.hp.out.pos _),
    Nat.add_right_cancel_iff]
private theorem degreeBlock_index_unique {t t' d : WittPolynomials.CoordIndex dep → ℕ} (h : d ∈ S.degreeBlock t) (h' : d ∈ S.degreeBlock t') : t = t' :=
  funext fun β => (h β).symm.trans (h' β)

theorem high_degrees_le_lift_exceptional : S.m.a.G.sub2 {d | S.P.N + Fintype.card (WittPolynomials.CoordIndex dep) * (S.P.Δ + 2) ≤ ∑ β, S.relativeDimensionGain d β} ≤
    S.m.lift (S.X.CoordPolynomial S.P) := by
  refine S.m.a.G.scheme_sub_le_sum_pair fun d hd => (S.m.singleton_le_lift_cell d).trans (S.m.mono ?_)
  have hDeviationMeasurable : MeasurableSet {ω : logT (WittPolynomials.CoordIndex dep) | ∀ β, |S.P.y ω β - S.relativeDimensionGain d β| ≤ 2} := by
    rw [Set.ofPred_forall]
    exact MeasurableSet.iInter fun β => measurableSet_le
      ((((measurable_pi_apply β).comp S.P.measurable_y).sub_const _).abs) measurable_const
  refine S.X.C.cell_mono_ae (S.P.measurableSet_truncated_strip.inter hDeviationMeasurable) S.P.measurableSet_boundary_region (LE.le.eventuallySubset ?_)
  rintro ω ⟨⟨hWitness, hx⟩, hy⟩
  refine ⟨fun β => ⟨(hWitness β).1, (hx β).1⟩, .inr ?_⟩
  have one : ∀ β, S.relativeDimensionGain d β ≤ (ω β).2 + (S.P.Δ + 2) := fun β => by
    have h₁ : S.P.A ≤ (ω β).1 + (ω β).2 := (hWitness β).1
    have h₂ : -2 ≤ S.P.A + S.P.Δ - (ω β).1 - S.relativeDimensionGain d β := (abs_le.1 (hy β)).1
    linarith
  have all := Finset.sum_le_sum fun β (_ : β ∈ Finset.univ) => one β
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at all
  exact le_of_add_le_add_right (le_trans hd all)
theorem lift_exceptional_le_high_degrees : S.m.lift (S.X.CoordPolynomial S.P) ≤ S.m.a.G.sub2 {d | S.P.N - 2 * Fintype.card (WittPolynomials.CoordIndex dep) ≤ ∑ β, S.relativeDimensionGain d β} := by
  refine (S.m.lift_cell_le_sub _ S.P.measurableSet_boundary_region).trans (S.m.a.G.sub_mono_on_support ?_)
  rintro d ⟨ω, ⟨⟨-, hO⟩, hWitness, -⟩, hy⟩ -
  have hN : S.P.N ≤ ∑ β, (ω β).2 := hO.resolve_left fun ⟨β, h⟩ => (hWitness β).2.not_ge h
  have one : ∀ β, (ω β).2 ≤ S.relativeDimensionGain d β + 2 := fun β => by
    have h₁ : (ω β).1 + (ω β).2 < S.P.A + S.P.Δ := (hWitness β).2
    have h₂ : S.P.A + S.P.Δ - (ω β).1 - S.relativeDimensionGain d β ≤ 2 := (abs_le.1 (hy β)).2
    linarith
  have all := Finset.sum_le_sum fun β (_ : β ∈ Finset.univ) => one β
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at all
  exact sub_le_iff_le_add.2 (by linarith)

variable {S}
theorem ShiftsDegreeProjections.mul {s s' : WittPolynomials.CoordIndex dep → ℕ} {f g} (h : S.ShiftsDegreeProjections s f) (h' : S.ShiftsDegreeProjections s' g) : S.ShiftsDegreeProjections (s + s') (f * g) :=
  fun d => by rw [mul_assoc, h', ← mul_assoc, h, mul_assoc, add_assoc, ← smul_add, add_comm s' s]
theorem ShiftsDegreeProjections.leadingCoefficientSpace {s : WittPolynomials.CoordIndex dep → ℕ} {f} (h : S.ShiftsDegreeProjections s f) (t : WittPolynomials.CoordIndex dep → ℕ) :
    (S.leadingCoefficientSpace t).mapEnd f ≤ S.leadingCoefficientSpace (t + s) :=
  CommutingPolynomialEvaluation.map_sub_le_of_maps_to _ h fun _ hd => (S.add_scaled_mem_degreeBlock_iff s).2 hd
theorem shift_of_mem_coefficient_space {s : WittPolynomials.WittMultiIndex dep} {f} (h : f ∈ WittPolynomials.scaledGradedPiece S.p (PrimeFieldClosure2 S.p) S.linearSubstitution S.m.a.T s) : S.ShiftsDegreeProjections s f := by
  intro d
  induction h using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨I, hI, rfl⟩ := hx
    rw [← show WittPolynomials.slotDegree S.p I = S.p ^ S.linearSubstitution • (s : WittPolynomials.CoordIndex dep → ℕ) from funext hI]
    exact S.m.a.shiftDegree I d
  | zero => rw [zero_mul, mul_zero]
  | add x y _ _ hx hy => rw [add_mul, mul_add, hx, hy]
  | smul c x _ hx => rw [smul_mul_assoc, mul_smul_comm, hx]
private theorem one_has_zero_shift : S.ShiftsDegreeProjections 0 1 := fun d => by rw [smul_zero, add_zero, one_mul, mul_one]
private theorem ShiftsDegreeProjections.pow {s : WittPolynomials.CoordIndex dep → ℕ} {f} (h : S.ShiftsDegreeProjections s f) (n : ℕ) : S.ShiftsDegreeProjections (n • s) (f ^ n) := by
  induction n with
  | zero => rw [zero_smul, pow_zero]; exact one_has_zero_shift
  | succ n ih => rw [succ_nsmul, pow_succ]; exact ih.mul h
private theorem ShiftsDegreeProjections.block_eq_zero_of_shift_ne {s a : WittPolynomials.CoordIndex dep → ℕ} {f} (h : S.ShiftsDegreeProjections s f) (hNonzero : s ≠ a) (t : WittPolynomials.CoordIndex dep → ℕ) :
    S.m.a.G.prob (S.degreeBlock (t + a)) * f * S.m.a.G.prob (S.degreeBlock t) = 0 :=
  CommutingPolynomialEvaluation.set_proj_mul_eq_zero_of_maps_out _ h fun _ hd hd' =>
    hNonzero (add_left_cancel (S.degreeBlock_index_unique ((S.add_scaled_mem_degreeBlock_iff s).2 hd) hd'))
variable (S)
theorem mu_monomial_has_shift (a : WittPolynomials.WittMultiIndex dep) : S.ShiftsDegreeProjections a (S.h.μ (MvPolynomial.monomial a 1)) := by
  induction a using Finsupp.induction with
  | zero => exact (map_one S.h.μ).symm ▸ one_has_zero_shift
  | single_add β n a _ _ ih =>
    rw [add_comm, MvPolynomial.monomial_add_single, map_mul, map_pow, Finsupp.coe_add, ← Finsupp.smul_single_one,
      Finsupp.coe_smul]
    exact ih.mul ((shift_of_mem_coefficient_space (S.h.lift.center_mem β)).pow n)
theorem graded_piece_shift_bound {Q : (WittPolynomials.CoordIndex dep → ℕ) → Prop} {f} (h : f ∈ WittPolynomials.gradedPiece S.p (PrimeFieldClosure2 S.p) (dep := WittPolynomials.slotLengths dep) S.m.a.T Q)
    (H : Set (WittPolynomials.CoordIndex dep → ℕ)) :
    (S.m.a.G.sub2 H).mapEnd f ≤ S.m.a.G.sub2 {d | ∃ d' ∈ H, ∃ w, Q w ∧ d = d' + w} := by
  refine (Submodule.span_le (p := CommutingPolynomialEvaluation.transporterSpace _ _)).2 ?_ h
  rintro _ ⟨I, hI, rfl⟩
  exact CommutingPolynomialEvaluation.map_sub_le_of_maps_to _ (S.m.a.shiftDegree I) fun d hd => ⟨d, hd, _, hI, rfl⟩

private theorem lead (a : WittPolynomials.WittMultiIndex dep) {U : Submodule (PrimeFieldClosure2 S.p) S.m.N.toSubmoduleModel.endomorphismAlgebra}
    (hU : ∀ s : WittPolynomials.WittMultiIndex dep, (∀ ω, WittPolynomials.dualIndexWeight S.p ω s = WittPolynomials.dualIndexWeight S.p ω a) → WittPolynomials.affineHeight2 S.p a < WittPolynomials.affineHeight2 S.p s →
      ∀ f, S.ShiftsDegreeProjections s f → f ∈ U) :
    S.h.ϱ (MvPolynomial.monomial a 1) - S.h.μ (MvPolynomial.monomial a 1) ∈ U := by
  have h := S.h.lift.lead a Finset.univ.toList (Finset.nodup_toList _) fun β => by simp
  rw [← CommutingPolynomialEvaluation.alg_hom_monomial_eq_prod] at h
  refine (iSup₂_le fun s hs f hf => hU s (CommutingPolynomialEvaluation.weighted_degree_eq_of_single_eq hs.1) hs.2 f (shift_of_mem_coefficient_space hf) : _ ≤ U) h

theorem rho_monomial_map_le_weight_blocks (a : WittPolynomials.WittMultiIndex dep) (t : WittPolynomials.CoordIndex dep → ℕ) : (S.leadingCoefficientSpace t).mapEnd (S.h.ϱ (MvPolynomial.monomial a 1)) ≤
    S.m.a.G.sub2 {d | ∃ s : WittPolynomials.WittMultiIndex dep, (∀ ω, WittPolynomials.dualIndexWeight S.p ω s = WittPolynomials.dualIndexWeight S.p ω a) ∧ d ∈ S.degreeBlock (t + s)} := by
  have one : ∀ s : WittPolynomials.WittMultiIndex dep, (∀ ω, WittPolynomials.dualIndexWeight S.p ω s = WittPolynomials.dualIndexWeight S.p ω a) → ∀ f, S.ShiftsDegreeProjections s f → f ∈ CommutingPolynomialEvaluation.transporterSpace (S.leadingCoefficientSpace t)
      (S.m.a.G.sub2 {d | ∃ s : WittPolynomials.WittMultiIndex dep, (∀ ω, WittPolynomials.dualIndexWeight S.p ω s = WittPolynomials.dualIndexWeight S.p ω a) ∧ d ∈ S.degreeBlock (t + s)}) :=
    fun s hs f hf => (hf.leadingCoefficientSpace t).trans (S.m.a.G.sub_mono_on_support fun d hd _ => ⟨s, hs, hd⟩)
  exact (Submodule.sub_mem_iff_left _ (one a (fun _ => rfl) _ (S.mu_monomial_has_shift a))).1 (S.lead a fun s hs _ => one s hs)
theorem rho_leading_block_eq_mu (a : WittPolynomials.WittMultiIndex dep) (t : WittPolynomials.CoordIndex dep → ℕ) :
    S.m.a.G.prob (S.degreeBlock (t + a)) * S.h.ϱ (MvPolynomial.monomial a 1) * S.m.a.G.prob (S.degreeBlock t) =
      S.h.μ (MvPolynomial.monomial a 1) * S.m.a.G.prob (S.degreeBlock t) := by
  have h := S.lead a (U := CommutingPolynomialEvaluation.stageSpace (S.m.a.G.prob (S.degreeBlock (t + a))) (S.m.a.G.prob (S.degreeBlock t)))
    fun s _ hs f hf => hf.block_eq_zero_of_shift_ne (fun e => hs.ne (by rw [DFunLike.coe_injective e])) t
  rw [CommutingPolynomialEvaluation.mem_sandwich_kernel_iff, mul_sub, sub_mul, sub_eq_zero] at h
  exact h.trans (CommutingPolynomialEvaluation.set_proj_mul_set_proj_of_maps_to _ (S.mu_monomial_has_shift a) fun _ hd => (S.add_scaled_mem_degreeBlock_iff a).2 hd)
theorem rho_block_zero_of_ne_height_le {a a' : WittPolynomials.WittMultiIndex dep} (hNonzero : a' ≠ a) (h : WittPolynomials.affineHeight2 S.p a ≤ WittPolynomials.affineHeight2 S.p a') (t : WittPolynomials.CoordIndex dep → ℕ) :
    S.m.a.G.prob (S.degreeBlock (t + a)) * S.h.ϱ (MvPolynomial.monomial a' 1) * S.m.a.G.prob (S.degreeBlock t) = 0 := by
  have one : ∀ s : WittPolynomials.WittMultiIndex dep, s ≠ a → ∀ f, S.ShiftsDegreeProjections s f →
      f ∈ CommutingPolynomialEvaluation.stageSpace (S.m.a.G.prob (S.degreeBlock (t + a))) (S.m.a.G.prob (S.degreeBlock t)) :=
    fun s hs f hf => hf.block_eq_zero_of_shift_ne (fun e => hs (DFunLike.coe_injective e)) t
  exact (Submodule.sub_mem_iff_left _ (one a' hNonzero _ (S.mu_monomial_has_shift a'))).1
    (S.lead a' fun s _ hs => one s fun e => (h.trans_lt hs).ne (by rw [e]))

private def top : WittPolynomials.WittMultiIndex dep := Finsupp.equivFunOnFinite.symm fun β => S.p ^ β.1.2 * S.sizeCeiling
private theorem kernel_eq_comap_top_monomial : S.monomialActionKernel = Sub.comapEnd (S.h.μ (MvPolynomial.monomial S.top 1)) ⊥ := by
  rw [MvPolynomial.monomial_eq, map_one, one_mul, Finsupp.prod_fintype _ _ fun _ => pow_zero _]
  rfl
theorem mu_monomial_kernel_le_top_kernel {a : WittPolynomials.WittMultiIndex dep} (h : ∀ β, a β ≤ S.p ^ β.1.2 * S.sizeCeiling) :
    Sub.comapEnd (S.h.μ (MvPolynomial.monomial a 1)) ⊥ ≤ S.monomialActionKernel := by
  have e : (MvPolynomial.monomial S.top 1 : WittPolynomials.CoordPolynomial (PrimeFieldClosure2 S.p) dep) =
      MvPolynomial.monomial (S.top - a) 1 * MvPolynomial.monomial a 1 := by
    rw [MvPolynomial.monomial_mul_monomial, one_mul, tsub_add_cancel_of_le (show a ≤ S.top from h)]
  rw [S.kernel_eq_comap_top_monomial, e, map_mul, ← (Sub.gc_mapEnd_comapEnd _).le_iff_le, Sub.mapEnd_mul,
    le_bot_iff.1 ((Sub.gc_mapEnd_comapEnd _).l_u_le ⊥), Sub.endoMap_bot]
theorem kernel_graded_of_intertwining : S.m.a.G.weightedCoeffBound S.monomialActionKernel := S.kernel_eq_comap_top_monomial ▸ S.m.a.G.kernel_graded_of_intertwining (S.mu_monomial_has_shift S.top)
end AffineWeightedSystem

end AuxiliaryTheory.CoordinateModels.AuxiliaryEstimate
