/- Reading edition
Computes volumes of coordinate slices and uses Gaussian density and tail estimates to
choose scaled parameters with a uniform positive lower bound on weighted simplex volume.
-/

module

public import P.CoordinateModels.W.WeightedSimplexAndWittCounts
import P.CoordinateModels.G.GaussianProductMeasureEstimates

@[expose] public section

open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.CoordinateModels.AuxiliaryEstimate
open FiniteRankModel SubmoduleModel

variable {B : Type} [Fintype B]

instance (j : B → ℕ) (κ : ℝ) : IsProbabilityMeasure (coordinateFamily j κ) := by unfold coordinateFamily; infer_instance
theorem measurable_weightedSum (s t : B → ℝ≥0) : Measurable (ratio_scalar_descends s t) := by
  unfold ratio_scalar_descends
  fun_prop
theorem measurable_coordSum : Measurable (lowerUnit : logT B → B → ℝ) := by
  unfold lowerUnit
  fun_prop
private theorem measurableSet_forall_coord {q : B → logT B → Prop} (h : ∀ β, MeasurableSet {ω | q β ω}) :
    MeasurableSet {ω | ∀ β, q β ω} := by
  rw [Set.ofPred_forall]
  exact MeasurableSet.iInter h
private theorem measurable_coordSum_apply (β : B) : Measurable fun ω : logT B => lowerUnit ω β :=
    (measurable_pi_apply β).comp measurable_coordSum
namespace Orthogonal2
variable (P : Orthogonal2)
theorem measurableSet_lower_region : MeasurableSet (P.admissibleRegion : Set (logT B)) :=
  measurableSet_forall_coord fun β => (measurableSet_le measurable_const (measurable_coordSum_apply β)).inter
    (measurableSet_le measurable_const (by fun_prop : Measurable fun ω : logT B => (ω β).2))
theorem measurableSet_boundary_region : MeasurableSet (P.exceptionalRegion : Set (logT B)) := by
  refine P.measurableSet_lower_region.inter (.union ?_ (measurableSet_le measurable_const (by fun_prop)))
  rw [Set.ofPred_exists]
  exact MeasurableSet.iUnion fun β => measurableSet_le measurable_const (measurable_coordSum_apply β)
theorem measurableSet_sum_strip : MeasurableSet (P.sumStrip : Set (logT B)) :=
  measurableSet_forall_coord fun β => (measurableSet_le measurable_const (measurable_coordSum_apply β)).inter
    (measurableSet_lt (measurable_coordSum_apply β) measurable_const)
theorem measurableSet_truncated_strip : MeasurableSet (P.boundedStrip : Set (logT B)) :=
  P.measurableSet_sum_strip.inter <| measurableSet_forall_coord fun β =>
    have h : Measurable fun ω : logT B => (ω β).2 := by fun_prop
    (measurableSet_le measurable_const h).inter (measurableSet_lt h measurable_const)
theorem measurable_y : Measurable (P.y : logT B → B → ℝ) := by
  unfold y
  fun_prop
theorem measurableSet_second_slice {G : Set (B → ℝ)} (h : MeasurableSet G) : MeasurableSet (P.secondCoordSlice G) :=
  P.measurableSet_sum_strip.inter ((by fun_prop : Measurable fun (ω : logT B) β => (ω β).2) h)
theorem measurableSet_y_slice {G : Set (B → ℝ)} (h : MeasurableSet G) : MeasurableSet (P.reflectedCoordSlice G) :=
  P.measurableSet_sum_strip.inter (P.measurable_y h)

private theorem volume_strip_inter_preimage (hΔ : 0 ≤ P.Δ) {g : ℝ × ℝ → ℝ}
    (hg : MeasurePreserving (fun u : ℝ × ℝ => (u.1 + u.2, g u)) volume volume)
    {G : Set (B → ℝ)} (h : MeasurableSet G) :
    volume (P.sumStrip ∩ {ω : logT B | (fun β => g (ω β)) ∈ G}) = ENNReal.ofReal (P.Δ ^ Fintype.card B) * volume G := by
  have hmp := (volume_measurePreserving_arrowProdEquivProdArrow ℝ ℝ B).comp
    (measurePreserving_pi (fun _ : B => volume) (fun _ : B => volume) fun _ => hg)
  have hMeasurable2 : MeasurableSet (Set.univ.pi fun _ : B => Set.Ico P.A (P.A + P.Δ)) :=
    MeasurableSet.univ_pi fun _ => measurableSet_Ico
  have hvol := hmp.measure_preimage (hMeasurable2.prod h).nullMeasurableSet
  rw [Measure.volume_eq_prod (B → ℝ), Measure.prod_prod, Real.volume_pi_Ico] at hvol
  simp only [add_sub_cancel_left, Finset.prod_const, Finset.card_univ, ← ENNReal.ofReal_pow hΔ] at hvol
  rw [← hvol]
  congr 1
  ext ω
  simp [sumStrip, lowerUnit, MeasurableEquiv.arrowProdEquivProdArrow, Equiv.arrowProdEquivProdArrow]

theorem volume_second_slice (hΔ : 0 ≤ P.Δ) {G : Set (B → ℝ)} (h : MeasurableSet G) :
    volume (P.secondCoordSlice G) = ENNReal.ofReal (P.Δ ^ Fintype.card B) * volume G :=
  P.volume_strip_inter_preimage hΔ (g := Prod.snd) (measurePreserving_add_prod volume volume) h
theorem volume_y_slice (hΔ : 0 ≤ P.Δ) {G : Set (B → ℝ)} (h : MeasurableSet G) :
    volume (P.reflectedCoordSlice G) = ENNReal.ofReal (P.Δ ^ Fintype.card B) * volume G := by
  refine P.volume_strip_inter_preimage hΔ (g := fun u => P.A + P.Δ - u.1) ?_ h
  have h₁ : MeasurePreserving (fun u : ℝ × ℝ => (u.1, u.1 + u.2)) volume volume :=
    measurePreserving_prod_add volume volume
  have h₂ : MeasurePreserving (Prod.map (id : ℝ → ℝ) fun t : ℝ => P.A + P.Δ - t) volume volume :=
    (MeasurePreserving.id volume).prod (Measure.measurePreserving_sub_left volume _)
  exact h₂.comp ((Measure.measurePreserving_swap).comp h₁)

private theorem flat (j : B → ℕ) {κ : ℝ} (hκ : 0 < κ) (hε : 0 < P.ε)
    (hε' : 100 * (Fintype.card B + 1) * P.ε ≤ 1) (hA : 0 ≤ P.A) (hΔ : 0 ≤ P.Δ) (hAN : P.A * P.N = P.ε * κ)
    (hN : P.N ^ 2 ≤ P.ε ^ 2 * κ) (hr : P.r = (GaussianDensities.productWeight j κ fun _ => (P.A, 0)) * P.Δ ^ Fintype.card B)
    {G : Set (B → ℝ)} (hG : ∀ x ∈ G, ∀ β, 0 ≤ x β ∧ x β ≤ 4 * P.N) {S : Set (logT B)} (hS : MeasurableSet S)
    (hvol : volume S = ENNReal.ofReal (P.Δ ^ Fintype.card B) * volume G)
    (hMeasurable2 : ∀ ω ∈ S, ∀ β, |(ω β).1 - P.A| ≤ 4 * P.N ∧ |(ω β).2| ≤ 4 * P.N) :
    |(coordinateFamily j κ).real S - P.r * volume.real G| ≤ 10 * Fintype.card B * P.ε * (P.r * volume.real G) := by
  have hVolumeGNeTop : volume G ≠ ⊤ :=
    ne_top_of_le_ne_top (isCompact_Icc (a := 0) (b := fun _ => 4 * P.N)).measure_ne_top
      (measure_mono fun x hx => ⟨fun β => (hG x hx β).1, fun β => (hG x hx β).2⟩)
  have hfin : volume S ≠ ⊤ := hvol ▸ ENNReal.mul_ne_top ENNReal.ofReal_ne_top hVolumeGNeTop
  have hVolumeScale : volume.real S = P.Δ ^ Fintype.card B * volume.real G := by
    rw [Measure.real, hvol, ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg hΔ _), Measure.real]
  have h := GaussianDensities.measure_real_near_const_density j hκ hS hfin fun ω hω =>
      GaussianDensities.product_density_near_bound j hκ hε hε' hA hAN hN (hMeasurable2 ω hω)
  rw [hVolumeScale] at h
  simpa only [hr, mul_assoc] using h
end Orthogonal2

private theorem exists_gaussian_tail_cutoff (b : ℕ) {n ε : ℝ} (hn : 0 < n) (hε : 0 < ε) :
    ∃ A : ℝ, 1 ≤ A ∧ 20 * n ≤ A ∧ Real.exp (-(A / (4 * n)) ^ 2) * 3 ^ b ≤ ε ^ 2 * ε ^ b := by
  have h₁ : Tendsto (fun A : ℝ => (A / (4 * n)) ^ 2) atTop atTop :=
    (tendsto_pow_atTop two_ne_zero).comp (tendsto_id.atTop_div_const (by positivity))
  have h₂ : Tendsto (fun A : ℝ => Real.exp (-(A / (4 * n)) ^ 2) * 3 ^ b) atTop (𝓝 (0 * 3 ^ b)) :=
    (Real.tendsto_exp_neg_atTop_nhds_zero.comp h₁).mul_const _
  rw [zero_mul] at h₂
  exact ((eventually_ge_atTop 1).and ((eventually_ge_atTop (20 * n)).and
    (h₂.eventually (eventually_le_nhds (by positivity))))).exists

private theorem exists_large_inverse_square_bound (m a : ℝ) {c : ℝ} (hc : 0 < c) : ∃ ρ : ℝ, 0 < ρ ∧ a ≤ ρ ∧ m / ρ ^ 2 ≤ c := by
  have h : Tendsto (fun ρ : ℝ => m / ρ ^ 2) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop two_ne_zero)
  exact ((eventually_gt_atTop 0).and ((eventually_ge_atTop a).and (h.eventually (eventually_le_nhds hc)))).exists

private theorem gaussian_density_scale_cancel (j : B → ℕ) (A d : ℝ) {σ : ℝ} (hσ : 0 < σ) :
    (GaussianDensities.productWeight j (σ ^ 2) fun _ => (A * σ, 0)) * (d * σ) ^ Fintype.card B * σ ^ Fintype.card B =
      (GaussianDensities.productWeight j 1 fun _ => (A, 0)) * d ^ Fintype.card B := by
  simp only [GaussianDensities.productWeight, GaussianDensities.planar_gaussian_pdf_rescale _ hσ,
      Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, mul_pow]
  field_simp
  ring

theorem exists_scaled_parameters (j : B → ℕ) {ε : ℝ} (hε : 0 < ε) (hε' : 100 * (Fintype.card B + 1) * ε ≤ 1) :
    ∃ A ρ v₀ σ₀ : ℝ, 0 < A ∧ 0 < v₀ ∧ ∀ σ, σ₀ ≤ σ → ∃ P : Orthogonal2, P.A = A * σ ∧ P.N = ε / A * σ ∧ P.R = ρ * σ ∧
      P.ε = ε ∧ P.withinBounds j (σ ^ 2) ∧ v₀ ≤ P.r * volume.real (simplex B P.N) := by
  set b := Fintype.card B with hb
  have hε₁ : ε ≤ 1 := by nlinarith [mul_nonneg (Nat.cast_nonneg b : (0 : ℝ) ≤ b) hε.le]
  obtain ⟨n, hn, hjn⟩ : ∃ n : ℝ, 0 < n ∧ ∀ β, (j β : ℝ) + 1 ≤ n :=
    ⟨(Finset.univ.sup j : ℕ) + 1, by positivity, fun β =>
      add_le_add_left (Nat.cast_le.2 (Finset.le_sup (Finset.mem_univ β))) 1⟩
  obtain ⟨A, hA₁, hAn, hABound⟩ := exists_gaussian_tail_cutoff b hn hε
  have hA : 0 < A := one_pos.trans_le hA₁
  set ν := ε / A with hν
  have hNuPos : 0 < ν := by positivity
  have hNuLeEps : ν ≤ ε := div_le_self hε.le hA₁
  have hAMulNu : A * ν = ε := by rw [hν]; field_simp
  set c := (GaussianDensities.productWeight j 1 fun _ => (A, 0)) * (ε * ν) ^ b with hc
  have hc₀ : 0 < c := mul_pos (Finset.prod_pos fun β _ => GaussianDensities.planar_gaussian_pdf_pos _ one_pos _) (by positivity)
  obtain ⟨ρ, hρ, hRhoBound, htail⟩ := exists_large_inverse_square_bound (∑ β, ((j β : ℝ) + 1)) (5 * ν)
    (c := ε ^ 2 * (c * (ε * ν) ^ b)) (by positivity)
  have hv₀ : 0 < (ν / b) ^ b := by
    rcases Nat.eq_zero_or_pos b with h | h
    · simp [h]
    · positivity
  refine ⟨A, ρ, c * (ν / b) ^ b, max 3 (8 / (ε * (ε * ν))), hA, mul_pos hc₀ hv₀, fun σ hSigmaLower => ?_⟩
  have hThreeLeSigma : 3 ≤ σ := (le_max_left _ _).trans hSigmaLower
  have hσ : 0 < σ := by linarith
  have hEightLeMul : 8 ≤ σ * (ε * (ε * ν)) := (div_le_iff₀ (by positivity)).1 ((le_max_right _ _).trans hSigmaLower)
  let P : Orthogonal2 :=
    { A := A * σ, N := ν * σ, Δ := ε * (ν * σ), R := ρ * σ, ε := ε, s := A * σ / (2 * n)
      r := (GaussianDensities.productWeight j (σ ^ 2) fun _ => (A * σ, 0)) * (ε * (ν * σ)) ^ b }
  have hr : P.r * σ ^ b = c := by simpa only [P, hc, hb, mul_assoc] using gaussian_density_scale_cancel j A (ε * ν) hσ
  have hr₀ : 0 < P.r := (mul_pos_iff_of_pos_right (pow_pos hσ b)).1 (hr ▸ hc₀)
  have hN : 0 < P.N := mul_pos hNuPos hσ
  have hΔ : 0 < P.Δ := mul_pos hε hN
  have hDeltaLeN : P.Δ ≤ P.N := mul_le_of_le_one_left hN.le hε₁
  have hFlat := @P.flat B _ j (σ ^ 2) (by positivity) hε hε' (mul_pos hA hσ).le hΔ.le
    (show A * σ * (ν * σ) = ε * σ ^ 2 by rw [← hAMulNu]; ring)
    (show (ν * σ) ^ 2 ≤ ε ^ 2 * σ ^ 2 by rw [mul_pow]; gcongr) rfl
  refine ⟨P, rfl, rfl, rfl, rfl, ?_, ?_⟩
  · refine
      { ε_pos := hε, scaled_card_mul_epsilon_le_one := hε', delta_eq_eps_mul_N := rfl, A_pos := mul_pos hA hσ
        hundred_le_lam := show 8 ≤ ε * (ε * (ν * σ)) by linarith
        five_mul_N_le_R := show 5 * (ν * σ) ≤ ρ * σ by nlinarith
        r_pos := hr₀
        hBoxMeasLo := fun G hG hG' => hFlat hG' (P.measurableSet_second_slice hG) (P.volume_second_slice hΔ.le hG) ?_
        hBoxMeasHi := fun G hG hG' => hFlat hG' (P.measurableSet_y_slice hG) (P.volume_y_slice hΔ.le hG) ?_
        tail := ?_
        hSNonneg := show 0 ≤ A * σ / (2 * n) by positivity
        importedHeightGapProof := fun β => ?_
        small := ?_ }
    · rintro ω ⟨hWitness, hx⟩ β
      have h₁ := hWitness β
      have h₂ := hG' _ hx β
      simp only [lowerUnit, abs_le] at h₁ h₂ ⊢
      refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith [h₁.1, h₁.2, h₂.1, h₂.2]
    · rintro ω ⟨hWitness, hx⟩ β
      have h₁ := hWitness β
      have h₂ := hG' _ hx β
      simp only [lowerUnit, Orthogonal2.y, abs_le] at h₁ h₂ ⊢
      refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith [h₁.1, h₁.2, h₂.1, h₂.2]
    · refine (GaussianDensities.measure_tail_second_coord_le j (by positivity) (mul_pos hρ hσ)).trans ?_
      have h₁ : P.r * P.Δ ^ b = c * (ε * ν) ^ b := by
        rw [← hr]
        simp only [P, mul_pow]
        ring
      rw [h₁, mul_pow, mul_div_mul_right _ _ (by positivity)]
      exact htail
    ·
      have hq : 5 * σ ≤ A * σ / (4 * n) := by
        rw [le_div_iff₀ (by positivity)]
        nlinarith
      have h₁ : A * σ / n ≤ (P.A + P.Δ) / (j β + 1) :=
        div_le_div₀ (add_pos (mul_pos hA hσ) hΔ).le (le_add_of_nonneg_right hΔ.le) (by positivity) (hjn β)
      have h₂ : P.N ≤ σ := mul_le_of_le_one_left hσ.le (hNuLeEps.trans hε₁)
      have h₃ : A * σ / n = 4 * (A * σ / (4 * n)) := by field_simp
      have h₄ : P.s = 2 * (A * σ / (4 * n)) := by
        simp only [P]
        field_simp
        norm_num
      linarith
    · have h₁ : -P.s ^ 2 / (4 * σ ^ 2) = -(A / (4 * n)) ^ 2 := by
        simp only [P]
        field_simp
        norm_num
      rw [h₁, show P.Δ = ε * P.N from rfl, mul_pow 3, mul_pow ε, ← mul_assoc, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right hABound (pow_nonneg hN.le _)
  · have h₁ : c * (ν / b) ^ b = P.r * (P.N / b) ^ b := by
      rw [← hr, mul_assoc, ← mul_pow]
      congr 2
      simp only [P]
      ring
    rw [h₁]
    exact mul_le_mul_of_nonneg_left (simplex_volume_lower_bound hN) hr₀.le

end AuxiliaryTheory.CoordinateModels.AuxiliaryEstimate
