/- Reading edition
Defines bands of multidegrees whose relative gains lie in a slab, sandwiches them between
lifted cube cells, and combines measure comparisons to show their dimension equals r·Δ^n
up to a factor 1 ± Cε.
-/

module

public import P.CoordinateModels.K.KernelBoundsForGradedWittOperators
public import P.CoordinateModels.L.LatticeBoxCountsAndAveraging
import P.Auxiliary.R.RelativeMeasureAndDimensionIdentities

@[expose] public section

open MeasureTheory
open scoped BigOperators
noncomputable section
namespace AuxiliaryTheory.CoordinateModels.AuxiliaryEstimate.GradedAveraging
open FiniteRankModel SubmoduleModel

section Cube
variable {B : Type} [Fintype B]
def ResidueVector (B : Type) (x y : ℝ) : Set (B → ℝ) := Set.pi Set.univ fun _ => Set.Icc x y

omit [Fintype B] in
theorem mem_cube_iff {x y : ℝ} {v : B → ℝ} : v ∈ ResidueVector B x y ↔ ∀ β, x ≤ v β ∧ v β ≤ y := by
  simp only [ResidueVector, Set.mem_univ_pi, Set.mem_Icc]

theorem measurable_set_cube (x y : ℝ) : MeasurableSet (ResidueVector B x y) := .univ_pi fun _ => measurableSet_Icc

theorem volume_cube {x y : ℝ} (h : x ≤ y) : volume.real (ResidueVector B x y) = (y - x) ^ Fintype.card B := by
  rw [ResidueVector, Set.pi_univ_Icc, measureReal_def, Real.volume_Icc_pi_toReal (fun _ => h), Finset.prod_const,
    Finset.card_univ]
end Cube

variable {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ} (S : AffineWeightedSystem dep)

abbrev clippedFloor (β : WittPolynomials.CoordIndex dep) : ℝ := (S.p : ℝ) ^ β.1.2

theorem one_le_level_weight (β : WittPolynomials.CoordIndex dep) : 1 ≤ clippedFloor S β :=
  one_le_pow₀ (Nat.one_le_cast.2 S.hp.out.pos)

theorem hundred_card_eps_add_le_one : 100 * Fintype.card (WittPolynomials.CoordIndex dep) * S.P.ε + 100 *
    S.P.ε ≤ 1 := by linarith [S.ok.scaled_card_mul_epsilon_le_one]

theorem card_mul_epsilon_nonneg : 0 ≤ Fintype.card (WittPolynomials.CoordIndex dep) * S.P.ε :=
    mul_nonneg (Nat.cast_nonneg _) S.ok.ε_pos.le

theorem epsilon_le_one_div_hundred : S.P.ε ≤ 1 / 100 := by linarith [hundred_card_eps_add_le_one S, card_mul_epsilon_nonneg S]

theorem hundred_delta_le_N : 100 * S.P.Δ ≤ S.P.N := by
  have := mul_le_mul_of_nonneg_right (epsilon_le_one_div_hundred S) S.N_pos.le
  linarith [S.ok.delta_eq_eps_mul_N]

theorem relative_gain_bounds_of_mem_leading {t d : WittPolynomials.CoordIndex dep → ℕ} (h : d ∈ S.degreeBlock t)
    (β : WittPolynomials.CoordIndex dep) :
    t β / clippedFloor S β ≤ S.relativeDimensionGain d β ∧ S.relativeDimensionGain d β < t β / clippedFloor S β + 1 := by
  obtain ⟨low, high⟩ := S.mem_degreeBlock_iff_scaledDegree.1 h β
  refine ⟨low, high.trans_le ?_⟩
  rw [add_div]
  exact add_le_add le_rfl ((div_le_one (one_pos.trans_le (one_le_level_weight S β))).2 (one_le_level_weight S β))

def layerBand (a : ℝ) : Set (WittPolynomials.CoordIndex dep → ℕ) := ⋃ t ∈ gradedFamily (clippedFloor S) a S.P.Δ, S.degreeBlock t

variable {S} {a : ℝ}

theorem mem_layer_band_iff {d : WittPolynomials.CoordIndex dep → ℕ} : d ∈ layerBand S a ↔ ∀ β, ∃ t : ℕ,
    d β / S.p ^ S.linearSubstitution = t ∧
    a ≤ t / (S.p : ℝ) ^ β.1.2 ∧ t / (S.p : ℝ) ^ β.1.2 < a + S.P.Δ := by
  simp only [layerBand, Set.mem_iUnion, quotient_mem_graded_family_iff (one_le_level_weight S), exists_prop]
  exact ⟨fun ⟨t, ht, hd⟩ β => ⟨t β, hd β, ht β⟩, fun h => by
    choose t ht using h
    exact ⟨t, fun β => (ht β).2, fun β => (ht β).1⟩⟩

theorem relative_gain_bounds_of_mem_band {d : WittPolynomials.CoordIndex dep → ℕ} (h : d ∈ layerBand S a) (β :
    WittPolynomials.CoordIndex dep) :
    a ≤ S.relativeDimensionGain d β ∧ S.relativeDimensionGain d β < a + S.P.Δ + 1 := by
  simp only [layerBand, Set.mem_iUnion, quotient_mem_graded_family_iff (one_le_level_weight S), exists_prop] at h
  obtain ⟨t, ht, hd⟩ := h
  have controlled_approx_of_same_point := relative_gain_bounds_of_mem_leading S hd β
  constructor <;> linarith [(ht β).1, (ht β).2]

theorem mem_layer_band_of_bounds {d : WittPolynomials.CoordIndex dep → ℕ} (h : ∀ β, a + 1 ≤ S.relativeDimensionGain d β ∧
    S.relativeDimensionGain d β < a + S.P.Δ) :
    d ∈ layerBand S a := by
  have own : d ∈ S.degreeBlock fun β => d β / S.p ^ S.linearSubstitution := fun _ => rfl
  refine mem_layer_band_iff.2 fun β => ⟨_, rfl, ?_⟩
  have controlled_approx_of_same_point := relative_gain_bounds_of_mem_leading S own β
  constructor <;> linarith [(h β).1, (h β).2]

theorem dim_inf_band_eq_sum {Z : S.m.N.Sub Unit} (h : S.m.a.G.weightedCoeffBound Z) :
    size2 (Z ⊓ S.m.a.G.sub2 (layerBand S a)) = ∑ t ∈ gradedFamily (clippedFloor S) a S.P.Δ, size2 (Z ⊓ S.leadingCoefficientSpace t) :=
  h.dim_inf_sub_finset_iUnion _ _ fun _ _ _ _ hNe => Set.disjoint_left.2 fun _ hd hd' =>
    hNe (funext fun β => (hd β).symm.trans (hd' β))

theorem measure_interval_projection_sub_low {E : Set (logT (WittPolynomials.CoordIndex dep))} (hE : MeasurableSet E) :
    size2 (S.X.C.cell E) = (coordinateFamily (coordLevel dep) S.κ).real E := by
  rw [← S.X.law, ← S.X.C.valCell E hE, val_eq_dim]

theorem band_le_lift_outer_cube : S.m.a.G.sub2 (layerBand S a) ≤
    S.m.lift (S.X.C.cell (S.P.reflectedCoordSlice (ResidueVector _ (a - 2) (a + S.P.Δ + 3)))) := by
  refine S.m.a.G.scheme_sub_le_sum_pair fun d hd => (S.m.singleton_le_lift_cell d).trans (S.m.mono ?_)
  refine S.X.C.cell_mono_ae (S.P.measurableSet_truncated_strip.inter ?_) (S.P.measurableSet_y_slice (measurable_set_cube _ _))
    (LE.le.eventuallySubset fun ω hω => ⟨hω.1.1, mem_cube_iff.2 fun β => ?_⟩)
  · rw [Set.ofPred_forall]
    exact .iInter fun β => measurableSet_le
      (((measurable_pi_apply β).comp S.P.measurable_y).sub_const _).abs measurable_const
  · have controlled_approx_of_same_point := abs_le.1 (hω.2 β)
    have hBetaBounds := relative_gain_bounds_of_mem_band hd β
    constructor <;> linarith

theorem lift_inner_cube_le_band : S.m.lift (S.X.C.cell (S.P.reflectedCoordSlice (ResidueVector _ (a + 3) (a + S.P.Δ - 3)))) ≤
    S.m.a.G.sub2 (layerBand S a) := by
  refine (S.m.lift_cell_le_sub _ (S.P.measurableSet_y_slice (measurable_set_cube _ _))).trans (S.m.a.G.sub_mono_on_support ?_)
  rintro d ⟨ω, hω, hd⟩ -
  refine mem_layer_band_of_bounds fun β => ?_
  have controlled_approx_of_same_point := abs_le.1 (hd β)
  have hLevelEq := mem_cube_iff.1 hω.1.2 β
  constructor <;> linarith

theorem inner_cube_subset_good (ha : 2 * S.P.Δ ≤ a) (ha' : a + S.P.Δ ≤ 2 * S.P.N) :
    S.P.reflectedCoordSlice (ResidueVector (WittPolynomials.CoordIndex dep) (a + 3) (a + S.P.Δ - 3)) ⊆ S.P.boundedStrip := by
  refine fun ω hω => ⟨hω.1, fun β => ?_⟩
  have level := hω.1 β
  have hLevelEq := mem_cube_iff.1 hω.2 β
  simp only [Orthogonal2.y, lowerUnit] at level hLevelEq
  constructor <;> linarith [S.eight_le_delta, S.ok.five_mul_N_le_R, S.N_pos]

theorem measure_le_dim_lift {E : Set (logT (WittPolynomials.CoordIndex dep))} (hE : MeasurableSet E) (h : E ⊆ S.P.boundedStrip) :
    (coordinateFamily (coordLevel dep) S.κ).real E ≤ size2 (S.m.lift (S.X.C.cell E)) := by
  have hInterRegion : E ∩ S.P.admissibleRegion = E := Set.inter_eq_left.2 fun ω hω β => ⟨((h hω).1 β).1, ((h hω).2 β).1⟩
  have hInterOutsideEmpty : E ∩ (S.P.admissibleRegion \ S.P.boundedStrip) = ∅ := Set.eq_empty_of_forall_notMem fun ω hω => hω.2.2 (h hω.1)
  have := S.m.lowerBound5 (S.X.C.cell E)
  rwa [GeometricPoint2.M, GeometricPoint2.baseKernel, ← S.X.C.cellInter _ _ hE S.P.measurableSet_lower_region,
    ← S.X.C.cellInter _ _ hE (S.P.measurableSet_lower_region.diff S.P.measurableSet_truncated_strip), hInterRegion,
        hInterOutsideEmpty, S.X.C.cell_empty, dim_bot,
    sub_zero, measure_interval_projection_sub_low hE] at this

theorem dim_lift_le_measure_add {E : Set (logT (WittPolynomials.CoordIndex dep))} (hE : MeasurableSet E) :
    size2 (S.m.lift (S.X.C.cell E)) ≤
    (coordinateFamily (coordLevel dep) S.κ).real E + S.P.ε ^ 2 * (S.P.r * S.P.Δ ^ Fintype.card (WittPolynomials.CoordIndex dep)) := by
  have h₁ := S.m.upperBound5 (S.X.C.cell E)
  have h₂ : size2 (S.X.C.cell E ⊓ S.X.M S.P) ≤ size2 (S.X.C.cell E) := dim_mono inf_le_left
  linarith [dim_nonneg (S.X.C.cell E ⊓ S.X.baseKernel S.P), measure_interval_projection_sub_low (S := S) hE]

theorem dim_band_le (ha : 2 * S.P.Δ ≤ a) (ha' : a + S.P.Δ ≤ 2 * S.P.N) : size2 (S.m.a.G.sub2 (layerBand S a)) ≤
    (1 + (13 * Fintype.card (WittPolynomials.CoordIndex dep) + 1) * S.P.ε) * (S.P.r * S.P.Δ ^ Fintype.card
        (WittPolynomials.CoordIndex dep)) := by
  have hΔ := S.eight_le_delta
  have hb := hundred_card_eps_add_le_one S
  have hb₀ := card_mul_epsilon_nonneg S
  have hε := S.ok.ε_pos
  have flat := (abs_le.1 (S.ok.hBoxMeasHi (ResidueVector _ (a - 2) (a + S.P.Δ + 3)) (measurable_set_cube _ _) fun x hx β => by
    constructor <;> linarith [(mem_cube_iff.1 hx β).1, (mem_cube_iff.1 hx β).2, hundred_delta_le_N S])).2
  have side : (S.P.Δ + 5) ^ Fintype.card (WittPolynomials.CoordIndex dep) ≤ _ :=
    add_pow_le_of_small (ε := S.P.ε) (by linarith) (by norm_num) hε.le (by linarith [S.ok.hundred_le_lam]) (by linarith)
  rw [volume_cube (by linarith), show a + S.P.Δ + 3 - (a - 2) = S.P.Δ + 5 by ring] at flat
  have len := (dim_mono (band_le_lift_outer_cube (a := a))).trans (dim_lift_le_measure_add (S.P.measurableSet_y_slice
      (measurable_set_cube _ _)))
  have hX : 0 ≤ S.P.r * S.P.Δ ^ Fintype.card (WittPolynomials.CoordIndex dep) := mul_nonneg S.ok.r_pos.le (pow_nonneg (by linarith) _)
  have h₁ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left side S.ok.r_pos.le)
    (show 0 ≤ 1 + 10 * Fintype.card (WittPolynomials.CoordIndex dep) * S.P.ε by linarith)
  have h₂ : (1 + 10 * Fintype.card (WittPolynomials.CoordIndex dep) * S.P.ε) * (1 + 2 * Fintype.card
      (WittPolynomials.CoordIndex dep) * S.P.ε) + S.P.ε ^ 2 ≤
      1 + (13 * Fintype.card (WittPolynomials.CoordIndex dep) + 1) * S.P.ε := by nlinarith
  linarith [mul_le_mul_of_nonneg_right h₂ hX]

theorem le_dim_band (ha : 2 * S.P.Δ ≤ a) (ha' : a + S.P.Δ ≤ 2 * S.P.N) :
    (1 - (13 * Fintype.card (WittPolynomials.CoordIndex dep) + 1) * S.P.ε) * (S.P.r * S.P.Δ ^ Fintype.card
        (WittPolynomials.CoordIndex dep)) ≤
      size2 (S.m.a.G.sub2 (layerBand S a)) := by
  have hΔ := S.eight_le_delta
  have hb := hundred_card_eps_add_le_one S
  have hb₀ := card_mul_epsilon_nonneg S
  have hε := S.ok.ε_pos
  have flat := (abs_le.1 (S.ok.hBoxMeasHi (ResidueVector _ (a + 3) (a + S.P.Δ - 3)) (measurable_set_cube _ _) fun x hx β => by
    constructor <;> linarith [(mem_cube_iff.1 hx β).1, (mem_cube_iff.1 hx β).2, hundred_delta_le_N S])).1
  have side : _ ≤ (S.P.Δ - 6) ^ Fintype.card (WittPolynomials.CoordIndex dep) :=
    one_sub_mul_pow_le_sub_pow (ε := S.P.ε) _ (by linarith) (by linarith) (by linarith [S.ok.hundred_le_lam])
  rw [volume_cube (by linarith), show a + S.P.Δ - 3 - (a + 3) = S.P.Δ - 6 by ring] at flat
  have len := (measure_le_dim_lift (S.P.measurableSet_y_slice (measurable_set_cube _ _)) (inner_cube_subset_good ha ha')).trans
    (dim_mono lift_inner_cube_le_band)
  have hX : 0 ≤ S.P.r * S.P.Δ ^ Fintype.card (WittPolynomials.CoordIndex dep) := mul_nonneg S.ok.r_pos.le (pow_nonneg (by linarith) _)
  have h₁ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left side S.ok.r_pos.le)
    (show 0 ≤ 1 - 10 * Fintype.card (WittPolynomials.CoordIndex dep) * S.P.ε by linarith)
  have h₂ : 1 - (13 * Fintype.card (WittPolynomials.CoordIndex dep) + 1) * S.P.ε ≤
      (1 - 10 * Fintype.card (WittPolynomials.CoordIndex dep) * S.P.ε) * (1 - Fintype.card
          (WittPolynomials.CoordIndex dep) * S.P.ε) := by nlinarith
  linarith [mul_le_mul_of_nonneg_right h₂ hX]

end AuxiliaryTheory.CoordinateModels.AuxiliaryEstimate.GradedAveraging
