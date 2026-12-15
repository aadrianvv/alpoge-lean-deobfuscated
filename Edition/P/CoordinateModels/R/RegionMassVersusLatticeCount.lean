/- Reading edition
Compares the scaled volume of weighted regions with lattice point counts times a
leading-space dimension, proving monotonicity, approximation by the model measure, and
two-sided bounds under a general-position hypothesis.
-/

module

public import P.CoordinateModels.C.CellMeasuresOfLevelSets

@[expose] public section

open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.CoordinateModels.AuxiliaryEstimate.WeightedRegionComparison
open FiniteRankModel SubmoduleModel

variable {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ} (S : AffineWeightedSystem dep)

def weightedVolume (τ : WittPolynomials.CoordIndex dep → ℝ) (c N' : ℝ) : ℝ := S.P.r * volume.real (weightedSimplex τ c N')
def left_independent_input_proof (τ : WittPolynomials.CoordIndex dep → ℝ) (c : ℝ) : ℝ := (periodPoints2 (fun β : WittPolynomials.CoordIndex dep => (S.p : ℝ) ^ β.1.2) τ c S.P.N).ncard
def LaurentPoly (τ : WittPolynomials.CoordIndex dep → ℝ) : Prop := (∀ β, 0 ≤ τ β ∧ τ β ≤ 1) ∧ ∃ β, 1 / 2 ≤ τ β

theorem hundred_card_mul_epsilon_le_one : 100 * (Fintype.card (WittPolynomials.CoordIndex dep) * S.P.ε) ≤ 1 := by linarith [S.ok.scaled_card_mul_epsilon_le_one, S.ok.ε_pos]
theorem epsilon_le_one : S.P.ε ≤ 1 := by
  have : 0 ≤ Fintype.card (WittPolynomials.CoordIndex dep) * S.P.ε := mul_nonneg (Nat.cast_nonneg _) S.ok.ε_pos.le
  linarith [S.ok.scaled_card_mul_epsilon_le_one, S.ok.ε_pos]
theorem region_mass_nonneg (τ : WittPolynomials.CoordIndex dep → ℝ) (c N' : ℝ) : 0 ≤ weightedVolume S τ c N' := mul_nonneg S.ok.r_pos.le measureReal_nonneg
theorem region_mass_mono (τ : WittPolynomials.CoordIndex dep → ℝ) {c c' N₁ N₂ : ℝ} (hc : c ≤ c') (hN : N₁ ≤ N₂) : weightedVolume S τ c N₁ ≤ weightedVolume S τ c' N₂ :=
  mul_le_mul_of_nonneg_left (weightedSimplex_volume_mono hc hN) S.ok.r_pos.le
theorem base_region_mass_le : S.P.r * volume.real (simplex (WittPolynomials.CoordIndex dep) S.P.N) ≤ 2 * S.X.relativeMass S.P := by
  have pos : 0 ≤ S.P.r * volume.real (simplex (WittPolynomials.CoordIndex dep) S.P.N) := region_mass_nonneg S 0 0 _
  have controlled_approx_of_same_point := (abs_le.1 S.relativeMass_simplex_error).1
  nlinarith [hundred_card_mul_epsilon_le_one S]
theorem weighted_volume_le_twice_bound (τ : WittPolynomials.CoordIndex dep → ℝ) (c : ℝ) : weightedVolume S τ c S.P.N ≤ 2 * S.X.relativeMass S.P := by
  refine le_trans (mul_le_mul_of_nonneg_left (measureReal_mono ?_ (volume_weightedSimplex_ne_top _ _ _)) S.ok.r_pos.le) (base_region_mass_le S)
  exact fun x hx => ⟨hx.1, hx.2.1, by simp⟩

theorem measure_real_near_const_density (τ : WittPolynomials.CoordIndex dep → ℝ) (c : ℝ) : |(coordinateFamily (coordLevel dep) S.κ).real (S.P.secondCoordSlice (weightedSimplex τ c S.P.N)) - weightedVolume S τ c S.P.N| ≤
    20 * Fintype.card (WittPolynomials.CoordIndex dep) * S.P.ε * S.X.relativeMass S.P := by
  have flat := S.ok.hBoxMeasLo _ (measurableSet_weightedSimplex τ c S.P.N) fun x hx β =>
    ⟨(weightedSimplex_coord_bounds τ c _ x hx β).1, by linarith [(weightedSimplex_coord_bounds τ c _ x hx β).2, S.N_pos]⟩
  have pos : 0 ≤ 10 * Fintype.card (WittPolynomials.CoordIndex dep) * S.P.ε := by have := S.ok.ε_pos; positivity
  exact flat.trans ((mul_le_mul_of_nonneg_left (weighted_volume_le_twice_bound S τ c) pos).trans_eq (by ring))

theorem exists_enlarged_region_mass_le (dep : ι → ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (S : AffineWeightedSystem dep) (τ : WittPolynomials.CoordIndex dep → ℝ) (c : ℝ), LaurentPoly τ →
    weightedVolume S τ (c + 4 * Fintype.card (WittPolynomials.CoordIndex dep) * S.P.Δ) (S.P.N + 4 * Fintype.card (WittPolynomials.CoordIndex dep) * S.P.Δ) ≤
      weightedVolume S τ c S.P.N + C * S.P.ε * S.X.relativeMass S.P := by
  obtain ⟨C, hC, hUniformBound⟩ := exists_simplex_expansion_bound (WittPolynomials.CoordIndex dep)
  refine ⟨8 * Fintype.card (WittPolynomials.CoordIndex dep) * C, by positivity, fun S τ c hτ => ?_⟩
  have hΔ : 0 ≤ S.P.Δ := by linarith [S.eight_le_delta]
  have hε := S.ok.ε_pos
  have tensorPowBinomTerm := (hUniformBound S.P.N (4 * Fintype.card (WittPolynomials.CoordIndex dep) * S.P.Δ) S.N_pos (by positivity)
    (by linarith [card_mul_delta_le_hundredth S, S.N_pos])).2 τ c hτ.1 hτ.2
  have ratio : 4 * Fintype.card (WittPolynomials.CoordIndex dep) * S.P.Δ / S.P.N = 4 * Fintype.card (WittPolynomials.CoordIndex dep) * S.P.ε := by
    rw [S.ok.delta_eq_eps_mul_N, div_eq_iff S.N_pos.ne']
    ring
  rw [ratio] at tensorPowBinomTerm
  have hMulBound19 := mul_le_mul_of_nonneg_left tensorPowBinomTerm S.ok.r_pos.le
  have bound := mul_le_mul_of_nonneg_left (base_region_mass_le S)
    (show 0 ≤ C * (4 * Fintype.card (WittPolynomials.CoordIndex dep) * S.P.ε) by positivity)
  unfold weightedVolume
  linarith

variable {S} {t : WittPolynomials.CoordIndex dep → ℕ} {C₀ : ℝ}
theorem abs_dim_scale_sub_rate_le (h : S.GoodDegreeBlock t C₀) : |S.degreeScale * size2 (S.leadingCoefficientSpace t) - S.P.r| ≤ |C₀| * S.P.ε * S.P.r :=
  h.mass.trans (by have := S.ok.ε_pos; have := S.ok.r_pos; gcongr; exact le_abs_self C₀)

theorem region_mass_le_count_mul_dim (h : S.GoodDegreeBlock t C₀) {τ : WittPolynomials.CoordIndex dep → ℝ} (hτ : LaurentPoly τ) (c : ℝ) :
    weightedVolume S τ c S.P.N ≤ left_independent_input_proof S τ c * size2 (S.leadingCoefficientSpace t) + 2 * |C₀| * S.P.ε * S.X.relativeMass S.P := by
  have count := mul_le_mul_of_nonneg_right (scaled_volume_le_ncard_points (w := fun β : WittPolynomials.CoordIndex dep => (S.p : ℝ) ^ β.1.2)
    (fun β => one_le_prime_pow S _) (fun β => (hτ.1 β).1) c S.P.N) (CompleteValuedLattice.val_nonneg (S.leadingCoefficientSpace t))
  have mass := mul_le_mul_of_nonneg_right (abs_le.1 (abs_dim_scale_sub_rate_le h)).1
    (measureReal_nonneg (μ := volume) (s := weightedSimplex τ c S.P.N))
  have bound := mul_le_mul_of_nonneg_left (weighted_volume_le_twice_bound S τ c) (mul_nonneg (abs_nonneg C₀) S.ok.ε_pos.le)
  unfold weightedVolume left_independent_input_proof AffineWeightedSystem.degreeScale at *
  rw [val_eq_dim] at count
  linarith

theorem exists_count_mul_dim_le_mass (dep : ι → ℕ) (C₀ : ℝ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (S : AffineWeightedSystem dep) t, S.GoodDegreeBlock t C₀ →
    ∀ (τ : WittPolynomials.CoordIndex dep → ℝ) (c c' : ℝ), LaurentPoly τ → c + Fintype.card (WittPolynomials.CoordIndex dep) ≤ c' + 4 * Fintype.card (WittPolynomials.CoordIndex dep) * S.P.Δ →
      left_independent_input_proof S τ c * size2 (S.leadingCoefficientSpace t) ≤ weightedVolume S τ c' S.P.N + C * S.P.ε * S.X.relativeMass S.P := by
  obtain ⟨C, hC, tensorPowBinomTerm⟩ := exists_enlarged_region_mass_le dep
  refine ⟨C + |C₀| * (2 + C), by positivity, fun S t h τ c c' hτ hc => ?_⟩
  have hε := S.ok.ε_pos
  have hl := S.relativeMass_pos
  have count := mul_le_mul_of_nonneg_right (ncard_points_le_scaled_volume (w := fun β : WittPolynomials.CoordIndex dep => (S.p : ℝ) ^ β.1.2)
    (fun β => one_le_prime_pow S _) hτ.1 c S.P.N) (CompleteValuedLattice.val_nonneg (S.leadingCoefficientSpace t))
  have mass := mul_le_mul_of_nonneg_right (abs_le.1 (abs_dim_scale_sub_rate_le h)).2 (measureReal_nonneg (μ := volume)
    (s := weightedSimplex τ (c + Fintype.card (WittPolynomials.CoordIndex dep)) (S.P.N + Fintype.card (WittPolynomials.CoordIndex dep))))
  have wide : (Fintype.card (WittPolynomials.CoordIndex dep) : ℝ) * 1 ≤ Fintype.card (WittPolynomials.CoordIndex dep) * (4 * S.P.Δ) :=
    mul_le_mul_of_nonneg_left (by linarith [S.eight_le_delta]) (Nat.cast_nonneg _)
  have controlled_approx_of_same_point := (region_mass_mono S τ hc (N₁ := S.P.N + Fintype.card (WittPolynomials.CoordIndex dep)) (by linarith)).trans (tensorPowBinomTerm S τ c' hτ)
  have small : C * S.P.ε * S.X.relativeMass S.P ≤ C * 1 * S.X.relativeMass S.P := by gcongr; exact epsilon_le_one S
  have bound : weightedVolume S τ (c + Fintype.card (WittPolynomials.CoordIndex dep)) (S.P.N + Fintype.card (WittPolynomials.CoordIndex dep)) ≤ (2 + C) * S.X.relativeMass S.P := by
    linarith [weighted_volume_le_twice_bound S τ c']
  have hMulBound19 := mul_le_mul_of_nonneg_left bound (mul_nonneg (abs_nonneg C₀) hε.le)
  unfold weightedVolume left_independent_input_proof AffineWeightedSystem.degreeScale at *
  rw [val_eq_dim] at count
  linarith

variable (S)
theorem mem_period_points_zero_iff (ω : ι → ℝ) (c : ℝ) (a : WittPolynomials.WittMultiIndex dep) :
    a ∈ periodPoints2 (fun β : WittPolynomials.CoordIndex dep => (S.p : ℝ) ^ β.1.2) (fun β => ω β.1.1) c S.P.N ↔
      WittPolynomials.dualIndexWeight S.p 1 a < S.P.N ∧ WittPolynomials.dualIndexWeight S.p ω a ≤ c := by
  have := prime_cast_pos S
  simp only [weighted_degree_eq_sum, Pi.one_apply, one_mul]
  exact and_iff_right fun β => by positivity

theorem dim_tensor_eq_finrank_mul (t : WittPolynomials.CoordIndex dep → ℕ) (b : Submodule (PrimeFieldClosure2 S.p) (WittPolynomials.TruncatedDual S.p dep (PrimeFieldClosure2 S.p) S.P.N)) :
    size2 (S.partner t b) = Module.finrank (PrimeFieldClosure2 S.p) b * size2 (S.leadingCoefficientSpace t) := by
  rw [AffineWeightedSystem.partner, dim_tensor_span, LinearEquiv.finrank_map_eq]

theorem partner_mono (t : WittPolynomials.CoordIndex dep → ℕ) {b b' : Submodule (PrimeFieldClosure2 S.p) (WittPolynomials.TruncatedDual S.p dep (PrimeFieldClosure2 S.p) S.P.N)} (h : b ≤ b') :
    S.partner t b ≤ S.partner t b' := vectorTimesRow_le_iff.2 fun v hvMemMap => vectorTimesRow_le_iff.1 le_rfl v (Submodule.map_mono h hvMemMap)

theorem weighted_dual_mono (z : ι → ℤ) (T : Finset ι) {θ θ' : ℝ} (h : θ ≤ θ') : S.translatedWeightAnnihilator z T θ ≤ S.translatedWeightAnnihilator z T θ' := by
  rw [AffineWeightedSystem.translatedWeightAnnihilator, AffineWeightedSystem.translatedWeightAnnihilator, ← S.h.dist.projMap2 _ S.size_le_prime, ← S.h.dist.projMap2 _ S.size_le_prime]
  exact Submodule.map_mono (Submodule.map_mono
    (MvPolynomial.restrictSupport_mono _ fun a (ha : _ ≤ θ) => ha.trans h))

theorem finrank_weighted_dual_eq_count (z : ι → ℤ) (T : Finset ι) (θ : ℝ) :
    (Module.finrank (PrimeFieldClosure2 S.p) (S.translatedWeightAnnihilator z T θ) : ℝ) = left_independent_input_proof S (fun β => ratIndicator (coordinatesOverSlots dep T) β) θ := by
  rw [AffineWeightedSystem.translatedWeightAnnihilator, WittPolynomials.finrank_annihilator_vanishing, left_independent_input_proof]
  simp only [rat_indicator_eq_indicator_weight]
  exact congrArg (fun s : Set (WittPolynomials.WittMultiIndex dep) => (s.ncard : ℝ)) (Set.ext fun a => (mem_period_points_zero_iff S _ θ a).symm)

theorem card_le_finrank_add_count (ω : ι → ℝ≥0) (γ : ℝ) : (Fintype.card (LayeredIndex S.p dep S.P.N) : ℝ) ≤
    Module.finrank (PrimeFieldClosure2 S.p) (S.lowerWeightAnnihilator ω γ) + left_independent_input_proof S (fun β => ω β.1.1) γ := by
  have fin := finite_weighted_region_indices (w := fun β : WittPolynomials.CoordIndex dep => (S.p : ℝ) ^ β.1.2) fun β => one_le_prime_pow S _
  have total := mem_period_points_zero_iff S 0 0
  rw [S.card_layeredIndex_eq_ncard_points, AffineWeightedSystem.lowerWeightAnnihilator, WittPolynomials.finrank_annihilator_weight_lt, left_independent_input_proof, ← Nat.cast_add, Nat.cast_le]
  refine le_trans (Set.ncard_le_ncard (fun a ha => ?_) (.union ((fin 0 0 S.P.N).subset fun a ha => ?_) (fin _ _ _)))
    (Set.ncard_union_le _ _)
  · have lt := ((total a).1 ha).1
    exact (le_total γ _).imp (fun le => ⟨lt, le⟩) fun le => (mem_period_points_zero_iff S (fun l => ω l) γ a).2 ⟨lt, le⟩
  · exact (total a).2 ⟨ha.1, by simp [weighted_degree_eq_sum]⟩

theorem admissible_indicator_of_nonempty {T : Finset ι} (h : (coordinatesOverSlots dep T).Nonempty) : LaurentPoly fun β => (ratIndicator (coordinatesOverSlots dep T) β : ℝ) := by
  obtain ⟨β, hβ⟩ := h
  refine ⟨fun β => ?_, β, by norm_num [ratIndicator, hβ]⟩
  by_cases h : β ∈ coordinatesOverSlots dep T <;> simp [ratIndicator, h]

end AuxiliaryTheory.CoordinateModels.AuxiliaryEstimate.WeightedRegionComparison
