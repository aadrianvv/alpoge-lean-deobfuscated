/- Reading edition
Defines the submodule of polynomials whose action sends a leading space into a target, and
shows various low or high weight polynomial spaces lie in it, alongside weight and
relative gain arithmetic.
-/

module

public import P.CoordinateModels.A.AffineSliceDimensionEstimates
public import P.Auxiliary.E.EndomorphismImagesAndDimensionBounds

@[expose] public section

open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.CoordinateModels.AuxiliaryEstimate.WeightedRegionComparison
open FiniteRankModel SubmoduleModel

variable {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ}

omit [DecidableEq ι] in
theorem weighted_degree_eq_sum (p : ℕ) (ω : ι → ℝ) (a : WittPolynomials.WittMultiIndex dep) :
    WittPolynomials.dualIndexWeight p ω a = ∑ β : WittPolynomials.CoordIndex dep, ω β.1.1 * (a β / (p : ℝ) ^ β.1.2) := by
  rw [WittPolynomials.dualIndexWeight, Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp)]
  refine Finset.sum_congr rfl fun β _ => ?_
  rw [nsmul_eq_mul]
  ring

omit [Fintype ι] [DecidableEq ι] in
theorem restrict_support_le_of_monomials {K : Type} [Field K] {s : Set (WittPolynomials.WittMultiIndex dep)} {U : Submodule K (WittPolynomials.CoordPolynomial K dep)}
    (h : ∀ a ∈ s, MvPolynomial.monomial a 1 ∈ U) : MvPolynomial.restrictSupport K s ≤ U := fun φ hφ => by
  rw [φ.as_sum]
  refine U.sum_mem fun a ha => ?_
  have := U.smul_mem (φ.coeff a) (h a (hφ ha))
  rwa [MvPolynomial.smul_monomial, smul_eq_mul, mul_one] at this

theorem rat_indicator_eq_indicator_weight (T : Finset ι) (β : WittPolynomials.CoordIndex dep) : (ratIndicator (coordinatesOverSlots dep T) β : ℝ) = WittPolynomials.indicatorWeight2 T β.1.1 := by
  by_cases h : β.1.1 ∈ T <;> simp [ratIndicator, coordinatesOverSlots, WittPolynomials.indicatorWeight2, h]

theorem sum_indicator_mul_eq {B : Type} [Fintype B] [DecidableEq B] (T : Finset B) (f : B → ℝ) :
    ∑ β, (ratIndicator T β : ℝ) * f β = ∑ β ∈ T, f β := by
  rw [← Finset.sum_subset (Finset.subset_univ T) fun β _ h => by simp [ratIndicator, h]]
  exact Finset.sum_congr rfl fun β h => by simp [ratIndicator, h]

variable (S : AffineWeightedSystem dep)

def polysMappingInto (t : WittPolynomials.CoordIndex dep → ℕ) (L : S.m.N.Sub Unit) : Submodule (PrimeFieldClosure2 S.p) (WittPolynomials.CoordPolynomial (PrimeFieldClosure2 S.p) dep) where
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

theorem prime_cast_pos : (0 : ℝ) < S.p := Nat.cast_pos.2 S.hp.out.pos
theorem one_le_prime_pow (k : ℕ) : (1 : ℝ) ≤ (S.p : ℝ) ^ k := one_le_pow₀ (Nat.one_le_cast.2 S.hp.out.pos)
theorem relative_gain_nonneg (d : WittPolynomials.CoordIndex dep → ℕ) (β : WittPolynomials.CoordIndex dep) : 0 ≤ S.relativeDimensionGain d β := by
  have := prime_cast_pos S
  unfold AffineWeightedSystem.relativeDimensionGain AuxiliaryEstimate.relativeDimensionGain
  positivity
theorem relative_gain_add (d w : WittPolynomials.CoordIndex dep → ℕ) (β : WittPolynomials.CoordIndex dep) :
    S.relativeDimensionGain (d + w) β = S.relativeDimensionGain d β + w β / (S.p : ℝ) ^ (S.linearSubstitution + β.1.2) := by
  simp only [AffineWeightedSystem.relativeDimensionGain, AuxiliaryEstimate.relativeDimensionGain, Pi.add_apply, Nat.cast_add, add_div]
theorem card_mul_delta_le_hundredth : Fintype.card (WittPolynomials.CoordIndex dep) * S.P.Δ ≤ S.P.N / 100 := by
  have := S.ok.scaled_card_mul_epsilon_le_one
  have := S.ok.ε_pos
  have := S.N_pos
  rw [S.ok.delta_eq_eps_mul_N]
  nlinarith

variable {S} {t : WittPolynomials.CoordIndex dep → ℕ} {C₀ : ℝ}
theorem relative_gain_bounds_of_mem (h : S.GoodDegreeBlock t C₀) {s : WittPolynomials.WittMultiIndex dep} {d : WittPolynomials.CoordIndex dep → ℕ} (hd : d ∈ S.degreeBlock (t + s)) (β : WittPolynomials.CoordIndex dep) :
    2 * S.P.Δ + s β / (S.p : ℝ) ^ β.1.2 ≤ S.relativeDimensionGain d β ∧ S.relativeDimensionGain d β ≤ 3 * S.P.Δ + 1 + s β / (S.p : ℝ) ^ β.1.2 := by
  have hd := S.mem_degreeBlock_iff_scaledDegree.1 hd β
  have one : 1 / (S.p : ℝ) ^ β.1.2 ≤ 1 := div_le_one_of_le₀ (one_le_prime_pow S _) (pow_pos (prime_cast_pos S) _).le
  simp only [Pi.add_apply, Nat.cast_add, add_div] at hd
  constructor <;> linarith [h.low β, h.high β, hd.1, hd.2]

theorem low_degree_le_maps_into_core (h : S.GoodDegreeBlock t C₀) : WittPolynomials.dualWeightGE S.p dep (PrimeFieldClosure2 S.p) 1 S.P.N ≤ polysMappingInto S t (S.m.lift (S.X.CoordPolynomial S.P)) := by
  refine restrict_support_le_of_monomials fun a (ha : S.P.N ≤ _) => ?_
  refine (S.rho_monomial_map_le_weight_blocks a t).trans (le_trans (S.m.a.G.sub_mono_on_support ?_) S.high_degrees_le_lift_exceptional)
  rintro d ⟨s, hs, hd⟩ -
  have low := Finset.sum_le_sum fun β (_ : β ∈ Finset.univ) => (relative_gain_bounds_of_mem h hd β).1
  rw [← hs, weighted_degree_eq_sum] at ha
  simp only [Pi.one_apply, one_mul] at ha
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at low
  have : (Fintype.card (WittPolynomials.CoordIndex dep) : ℝ) * (S.P.Δ + 2) ≤ Fintype.card (WittPolynomials.CoordIndex dep) * (2 * S.P.Δ) :=
    mul_le_mul_of_nonneg_left (by linarith [S.eight_le_delta]) (Nat.cast_nonneg _)
  show _ ≤ _
  linarith

theorem map_vector_le_of_mem {Z : S.Ω.Sub Unit} {v : LayeredIndex S.p dep S.P.N → PrimeFieldClosure2 S.p}
    (hWitness : ∑ a, v a • MvPolynomial.monomial a.1 1 ∈ polysMappingInto S t (S.m.lift Z)) : (S.leadingCoefficientSpace t).mapVector v ≤ S.blockRelationSpace t Z := by
  intro x hx
  obtain ⟨g, hg, rfl⟩ := Sub.mem_vectorImage.1 hx
  refine ⟨Sub.mem_step_iff_fixed.2 fun a => (S.leadingCoefficientSpace t).1.smul_mem (v a) hg, hWitness ⟨_, hg, funext fun _ => ?_⟩⟩
  simp [endMatrixAction_apply, AffineWeightedSystem.monomialActionMatrix]

theorem lift_le_lift_inf_sup (Y : S.Ω.Sub Unit) : S.m.lift Y ≤ S.m.lift (S.X.M S.P ⊓ Y ⊔ S.X.CoordPolynomial S.P) := by
  rw [← S.m.liftEq Y, inf_comm]
  exact S.m.mono (sup_le_sup_left S.baseKernel_le_exceptional _)

theorem graded_piece_map_le {f : S.m.N.toSubmoduleModel.endomorphismAlgebra} (hf : f ∈ WittPolynomials.gradedPiece S.p (PrimeFieldClosure2 S.p) (dep := WittPolynomials.slotLengths dep) S.m.a.T
    fun w => (S.p : ℝ) ≤ ∑ β, (w β : ℝ) / (S.p : ℝ) ^ (S.linearSubstitution + β.1.2)) (U : S.m.N.Sub Unit) :
    U.mapEnd f ≤ S.m.lift (S.X.CoordPolynomial S.P) := by
  refine (Sub.map_end_mono f (le_top.trans S.m.a.G.sub_univ.ge)).trans ((S.graded_piece_shift_bound hf _).trans ?_)
  refine le_trans (S.m.a.G.sub_mono_on_support ?_) S.high_degrees_le_lift_exceptional
  rintro _ ⟨d, -, w, hw, rfl⟩ -
  have : (Fintype.card (WittPolynomials.CoordIndex dep) : ℝ) * (S.P.Δ + 2) ≤ Fintype.card (WittPolynomials.CoordIndex dep) * (2 * S.P.Δ) :=
    mul_le_mul_of_nonneg_left (by linarith [S.eight_le_delta]) (Nat.cast_nonneg _)
  have nonneg : 0 ≤ ∑ β, S.relativeDimensionGain d β := Finset.sum_nonneg fun β _ => relative_gain_nonneg S d β
  show _ ≤ _
  simp only [relative_gain_add, Finset.sum_add_distrib]
  linarith [card_mul_delta_le_hundredth S, S.cut, S.ok.five_mul_N_le_R, S.eight_le_delta, S.N_pos]

theorem graded_map_le_of_low_weight (h : S.GoodDegreeBlock t C₀) (z : WittPolynomials.CoordIndex dep → ℤ) (T : Finset ι) {θ : ℝ} {a : WittPolynomials.WittMultiIndex dep}
    (ha : WittPolynomials.dualIndexWeight S.p (WittPolynomials.indicatorWeight2 T) a ≤ θ - 3 * Fintype.card (WittPolynomials.CoordIndex dep) * S.P.Δ) {J : S.m.N.toSubmoduleModel.endomorphismAlgebra}
    (hIndexJ : J ∈ WittPolynomials.gradedPiece S.p (PrimeFieldClosure2 S.p) (dep := WittPolynomials.slotLengths dep) S.m.a.T fun w => ∀ β, w β ≤ 2 * S.p ^ (S.linearSubstitution + β.1.2)) :
    (S.leadingCoefficientSpace t).mapEnd
        (WittPolynomials.val (dep := WittPolynomials.slotLengths dep) S.m.a.T (WittPolynomials.integerWittPoint S.p (PrimeFieldClosure2 S.p) z) * J * S.h.ϱ (MvPolynomial.monomial a 1)) ≤
      S.m.lift (S.X.Y z (ratIndicator (coordinatesOverSlots dep T)) 0 ((coordinatesOverSlots dep T).card * S.P.A - θ)) := by
  rw [Sub.mapEnd_mul, Sub.mapEnd_mul]
  refine (Sub.map_end_mono _ ((Sub.map_end_mono J (S.rho_monomial_map_le_weight_blocks a t)).trans (S.graded_piece_shift_bound hIndexJ _))).trans ?_
  refine S.m.a.G.endoMap_sub_le_sup ?_
  rintro _ ⟨d, ⟨s, hs, hd⟩, w, hw, rfl⟩
  refine S.m.move z _ _ _ ?_
  have hUniformLower : ∀ β ∈ coordinatesOverSlots dep T, S.P.A - (2 * S.P.Δ + 6) - s β / (S.p : ℝ) ^ β.1.2 ≤
      S.P.A + S.P.Δ - 3 - S.relativeDimensionGain (d + w) β := fun β _ => by
    have two : w β / (S.p : ℝ) ^ (S.linearSubstitution + β.1.2) ≤ 2 :=
      (div_le_iff₀ (pow_pos (prime_cast_pos S) _)).2 (by exact_mod_cast hw β)
    linarith [relative_gain_add S d w β, (relative_gain_bounds_of_mem h hd β).2]
  refine le_trans ?_ (Finset.sum_le_sum hUniformLower)
  rw [← hs, weighted_degree_eq_sum] at ha
  simp only [← rat_indicator_eq_indicator_weight, sum_indicator_mul_eq] at ha
  have card : ((coordinatesOverSlots dep T).card : ℝ) * (2 * S.P.Δ + 6) ≤ Fintype.card (WittPolynomials.CoordIndex dep) * (3 * S.P.Δ) :=
    mul_le_mul (Nat.cast_le.2 (Finset.card_le_univ _)) (by linarith [S.eight_le_delta]) (by linarith [S.eight_le_delta])
      (Nat.cast_nonneg _)
  rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
  linarith

theorem shifted_low_weight_le_maps_into (h : S.GoodDegreeBlock t C₀) (z : ι → ℤ) (T : Finset ι) (θ : ℝ) :
    (WittPolynomials.dualWeightLE S.p dep (PrimeFieldClosure2 S.p) (WittPolynomials.indicatorWeight2 T) (θ - 3 * Fintype.card (WittPolynomials.CoordIndex dep) * S.P.Δ)).map
      (LinearMap.mulLeft (PrimeFieldClosure2 S.p) (S.h.e z)) ≤ polysMappingInto S t (S.m.lift (S.translatedThresholdSub z T θ)) := by
  refine Submodule.map_le_iff_le_comap.2 (restrict_support_le_of_monomials fun a ha => ?_)
  obtain ⟨J, hIndexJ, err⟩ := S.h.lift.point z
  have main := (graded_map_le_of_low_weight h (fun β => z β.1.1) T ha hIndexJ).trans (lift_le_lift_inf_sup _)
  have small := (graded_piece_map_le err ((S.leadingCoefficientSpace t).mapEnd (S.h.ϱ (MvPolynomial.monomial a 1)))).trans
    (S.m.mono (le_sup_right : _ ≤ S.translatedThresholdSub z T θ))
  rw [← Sub.mapEnd_mul] at small
  have total := (Sub.mapEnd_add_le _ _ _).trans (sup_le main small)
  rw [← add_mul, add_sub_cancel, ← map_mul] at total
  exact total

theorem measurable_set_ratio_ge {B : Type} [Fintype B] (s t : B → ℝ≥0) (c : ℝ) :
    MeasurableSet {ω : logT B | c ≤ ratio_scalar_descends s t ω} := measurableSet_le measurable_const (measurable_weightedSum s t)

theorem high_weight_le_maps_into (h : S.GoodDegreeBlock t C₀) (ω : ι → ℝ≥0) (γ : ℝ) :
    WittPolynomials.dualWeightGE S.p dep (PrimeFieldClosure2 S.p) (fun l => ω l) γ ≤ polysMappingInto S t (S.m.lift (S.weightedThresholdSub ω γ)) := by
  refine restrict_support_le_of_monomials fun a (ha : γ ≤ _) => ?_
  refine (S.rho_monomial_map_le_weight_blocks a t).trans (S.m.a.G.scheme_sub_le_sum_pair ?_)
  rintro d ⟨s, hs, hd⟩
  refine (S.m.singleton_le_lift_cell d).trans (le_trans (S.m.mono ?_) (lift_le_lift_inf_sup _))
  have hBoxMeasurable : MeasurableSet {x : logT (WittPolynomials.CoordIndex dep) | ∀ β, |S.P.y x β - S.relativeDimensionGain d β| ≤ 2} := by
    have := S.P.measurable_y (B := WittPolynomials.CoordIndex dep)
    rw [Set.ofPred_forall]
    exact .iInter fun β => measurableSet_le (by fun_prop) measurable_const
  rw [S.X.zero_eq_cell]
  refine S.X.C.cell_mono_ae (S.P.measurableSet_truncated_strip.inter hBoxMeasurable) (measurable_set_ratio_ge _ _ _)
    (LE.le.eventuallySubset ?_)
  rintro x ⟨⟨box, -⟩, hBoxMem⟩
  rw [← hs, weighted_degree_eq_sum] at ha
  refine ha.trans (Finset.sum_le_sum fun β _ => ?_)
  have v : S.P.A ≤ (x β).1 + (x β).2 := (box β).1
  have y : -2 ≤ S.P.A + S.P.Δ - (x β).1 - S.relativeDimensionGain d β := (abs_le.1 (hBoxMem β)).1
  rw [Pi.zero_apply, NNReal.coe_zero, zero_mul, zero_add]
  exact mul_le_mul_of_nonneg_left (by linarith [(relative_gain_bounds_of_mem h hd β).1, S.eight_le_delta]) (ω _).2

end AuxiliaryTheory.CoordinateModels.AuxiliaryEstimate.WeightedRegionComparison
