/- Reading edition
Estimates Gaussian mass on a bounded region, proves a density scaling identity and
constructs admissible orthogonal parameters with an explicit lower bound on weighted
simplex volume.
-/

import P.Arithmetic.U.UniformDimensionComparisonStatementsPart2

open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.E.UniformDimensionBounds
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels AuxiliaryTheory.CoordinateModels.AuxiliaryEstimate
open FiniteRankModel SubmoduleModel

theorem gaussian_region_mass_error_bound (P : Orthogonal2) {B : Type} [Fintype B] (j : B → ℕ) {κ : ℝ} (hκ : 0 < κ) (hε : 0 < P.ε)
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
  have h := GaussianDensities.measure_real_near_const_density j hκ hS hfin fun ω hω => GaussianDensities.product_density_near_bound j hκ hε hε' hA hAN hN (hMeasurable2 ω hω)
  rw [hVolumeScale] at h
  simpa only [hr, mul_assoc] using h

theorem scaled_density_volume_eq {B : Type} [Fintype B] (j : B → ℕ) (A d : ℝ) {σ : ℝ} (hσ : 0 < σ) :
    (GaussianDensities.productWeight j (σ ^ 2) fun _ => (A * σ, 0)) * (d * σ) ^ Fintype.card B * σ ^ Fintype.card B =
      (GaussianDensities.productWeight j 1 fun _ => (A, 0)) * d ^ Fintype.card B := by
  simp only [GaussianDensities.productWeight, GaussianDensities.planar_gaussian_pdf_rescale _ hσ, Finset.prod_div_distrib, Finset.prod_const,
    Finset.card_univ, mul_pow]
  field_simp
  ring

theorem comparison_height_tail_bounds (b n : ℕ) {ε : ℝ} (hn : 1 ≤ n) (hε : 0 < ε) (hε₁ : ε ≤ 1) :
    1 ≤ comparisonHeight b n ε ∧ 20 * (n : ℝ) ≤ comparisonHeight b n ε ∧
      Real.exp (-(comparisonHeight b n ε / (4 * n)) ^ 2) * 3 ^ b ≤ ε ^ 2 * ε ^ b := by
  have hnNonneg : (1 : ℝ) ≤ n := by exact_mod_cast hn
  set X : ℝ := (b + 2) * Real.log (1 / ε) + b * Real.log 3 with hX
  have hl : 0 ≤ Real.log (1 / ε) := Real.log_nonneg (by rw [le_div_iff₀ hε]; linarith)
  have hLogThreeNonneg : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num)
  have hXNonneg : 0 ≤ X := by positivity
  set M : ℝ := max 5 (Real.sqrt X) with hM
  have hA : comparisonHeight b n ε = 4 * n * M := rfl
  have hq : comparisonHeight b n ε / (4 * n) = M := by
    rw [hA]; exact mul_div_cancel_left₀ M (by positivity)
  have hFiveLeM : 5 ≤ M := le_max_left _ _
  refine ⟨?_, ?_, ?_⟩
  · rw [hA]; nlinarith
  · rw [hA]; nlinarith
  · rw [hq]
    have hXLeMSq : X ≤ M ^ 2 := by
      have h1 : Real.sqrt X ≤ M := le_max_right _ _
      have h2 := Real.sq_sqrt hXNonneg
      nlinarith [Real.sqrt_nonneg X]
    have hExpNegMSqLe : Real.exp (-M ^ 2) ≤ Real.exp (-X) := Real.exp_le_exp.2 (by linarith)
    have hExpMulPowEq : Real.exp (-X) * 3 ^ b = ε ^ 2 * ε ^ b := by
      have e1 : -X = ((b + 2 : ℕ) : ℝ) * Real.log ε + -((b : ℝ) * Real.log 3) := by
        rw [hX, one_div, Real.log_inv]; push_cast; ring
      rw [e1, Real.exp_add, Real.exp_neg, Real.exp_nat_mul, Real.exp_log hε, Real.exp_nat_mul,
        Real.exp_log (by norm_num : (0 : ℝ) < 3)]
      have h3 : (3 : ℝ) ^ b ≠ 0 := by positivity
      field_simp
      ring
    calc Real.exp (-M ^ 2) * 3 ^ b ≤ Real.exp (-X) * 3 ^ b := by gcongr
      _ = ε ^ 2 * ε ^ b := hExpMulPowEq

theorem exp_div_pow_le_joint_density {B : Type} [Fintype B] (j : B → ℕ) (n : ℕ) (A : ℝ) (hjn : ∀ β, j β + 1 ≤ n) :
    (Real.exp (-A ^ 2 / 2) / (2 * Real.pi * n)) ^ Fintype.card B ≤ GaussianDensities.productWeight j 1 fun _ => (A, 0) := by
  unfold GaussianDensities.productWeight
  rw [← Finset.card_univ, ← Finset.prod_const]
  gcongr with β hβ
  rw [GaussianDensities.planar_gaussian_pdf_eq _ one_pos]
  have hj : (1 : ℝ) ≤ (j β : ℝ) + 1 := by
    have := (Nat.cast_nonneg (j β) : (0 : ℝ) ≤ _); linarith
  have hjLt6 : (j β : ℝ) + 1 ≤ n := by exact_mod_cast hjn β
  have e : (A, (0 : ℝ)).1 ^ 2 + (A, (0 : ℝ)).2 ^ 2 = A ^ 2 := by simp
  rw [e, mul_one]
  have h1 : (2 * Real.pi * (n : ℝ))⁻¹ ≤ (2 * Real.pi * ((j β : ℝ) + 1))⁻¹ := by
    apply inv_anti₀ (by positivity)
    gcongr
  have h2 : Real.exp (-A ^ 2 / 2) ≤ Real.exp (-A ^ 2 / (2 * ((j β : ℝ) + 1))) := by
    apply Real.exp_le_exp.2
    have h3 : A ^ 2 / (2 * ((j β : ℝ) + 1)) ≤ A ^ 2 / 2 :=
      div_le_div_of_nonneg_left (sq_nonneg A) (by norm_num) (by linarith)
    rw [neg_div, neg_div]
    linarith
  rw [div_eq_mul_inv, mul_comm (2 * Real.pi * ((j β : ℝ) + 1))⁻¹]
  exact mul_le_mul h2 h1 (by positivity) (by positivity)

theorem exists_scaled_orthogonal_parameters {B : Type} [Fintype B] (j : B → ℕ) {ε n A ρ : ℝ} (hε : 0 < ε)
    (hε' : 100 * (Fintype.card B + 1) * ε ≤ 1) (hn : 0 < n) (hjn : ∀ β, (j β : ℝ) + 1 ≤ n)
    (hA₁ : 1 ≤ A) (hAn : 20 * n ≤ A)
    (hLogPowLe4 : Real.exp (-(A / (4 * n)) ^ 2) * 3 ^ Fintype.card B ≤ ε ^ 2 * ε ^ Fintype.card B)
    (hρ : 0 < ρ) (hFiveNu : 5 * (ε / A) ≤ ρ)
    (htail : (∑ β, ((j β : ℝ) + 1)) / ρ ^ 2 ≤
      ε ^ 2 * ((GaussianDensities.productWeight j 1 fun _ => (A, 0)) * (ε * (ε / A)) ^ Fintype.card B * (ε * (ε / A)) ^ Fintype.card B)) :
    ∀ σ, max 3 (8 / (ε * (ε * (ε / A)))) ≤ σ → ∃ P : Orthogonal2, P.A = A * σ ∧ P.N = ε / A * σ ∧ P.R = ρ * σ ∧
      P.ε = ε ∧ P.withinBounds j (σ ^ 2) ∧
      (GaussianDensities.productWeight j 1 fun _ => (A, 0)) * (ε * (ε / A)) ^ Fintype.card B * ((ε / A) / Fintype.card B) ^ Fintype.card B
        ≤ P.r * volume.real (simplex B P.N) := by
  set b := Fintype.card B with hb
  have hε₁ : ε ≤ 1 := by nlinarith [mul_nonneg (Nat.cast_nonneg b : (0 : ℝ) ≤ b) hε.le]
  have hA : 0 < A := one_pos.trans_le hA₁
  set ν := ε / A with hν
  have hNuPos6 : 0 < ν := by positivity
  have hNuLeEps : ν ≤ ε := div_le_self hε.le hA₁
  have hAMulNu : A * ν = ε := by rw [hν]; field_simp
  set c := (GaussianDensities.productWeight j 1 fun _ => (A, 0)) * (ε * ν) ^ b with hc
  have hc₀ : 0 < c := mul_pos (Finset.prod_pos fun β _ => GaussianDensities.planar_gaussian_pdf_pos _ one_pos _) (by positivity)
  intro σ hMaxLeSigma
  have hThreeLeSigma : 3 ≤ σ := (le_max_left _ _).trans hMaxLeSigma
  have hσ : 0 < σ := by linarith
  have hEightLeMul : 8 ≤ σ * (ε * (ε * ν)) := (div_le_iff₀ (by positivity)).1 ((le_max_right _ _).trans hMaxLeSigma)
  let P : Orthogonal2 :=
    { A := A * σ, N := ν * σ, Δ := ε * (ν * σ), R := ρ * σ, ε := ε, s := A * σ / (2 * n)
      r := (GaussianDensities.productWeight j (σ ^ 2) fun _ => (A * σ, 0)) * (ε * (ν * σ)) ^ b }
  have hr : P.r * σ ^ b = c := by simpa only [P, hc, hb, mul_assoc] using scaled_density_volume_eq j A (ε * ν) hσ
  have hr₀ : 0 < P.r := (mul_pos_iff_of_pos_right (pow_pos hσ b)).1 (hr ▸ hc₀)
  have hN : 0 < P.N := mul_pos hNuPos6 hσ
  have hΔ : 0 < P.Δ := mul_pos hε hN
  have hDeltaLeN : P.Δ ≤ P.N := mul_le_of_le_one_left hN.le hε₁
  have hSigmaSqBound := @gaussian_region_mass_error_bound P B _ j (σ ^ 2) (by positivity) hε hε' (mul_pos hA hσ).le hΔ.le
    (show A * σ * (ν * σ) = ε * σ ^ 2 by rw [← hAMulNu]; ring)
    (show (ν * σ) ^ 2 ≤ ε ^ 2 * σ ^ 2 by rw [mul_pow]; gcongr) rfl
  refine ⟨P, rfl, rfl, rfl, rfl, ?_, ?_⟩
  · refine
      { ε_pos := hε, scaled_card_mul_epsilon_le_one := hε', delta_eq_eps_mul_N := rfl, A_pos := mul_pos hA hσ
        hundred_le_lam := show 8 ≤ ε * (ε * (ν * σ)) by linarith
        five_mul_N_le_R := show 5 * (ν * σ) ≤ ρ * σ by nlinarith
        r_pos := hr₀
        hBoxMeasLo := fun G hG hG' => hSigmaSqBound hG' (P.measurableSet_second_slice hG) (P.volume_second_slice hΔ.le hG) ?_
        hBoxMeasHi := fun G hG hG' => hSigmaSqBound hG' (P.measurableSet_y_slice hG) (P.volume_y_slice hΔ.le hG) ?_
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
      exact mul_le_mul_of_nonneg_right hLogPowLe4 (pow_nonneg hN.le _)
  · have h₁ : c * (ν / b) ^ b = P.r * (P.N / b) ^ b := by
      rw [← hr, mul_assoc, ← mul_pow]
      congr 2
      simp only [P]
      ring
    rw [h₁]
    exact mul_le_mul_of_nonneg_left (simplex_volume_lower_bound hN) hr₀.le

theorem hFix6 : orthogonalParameterExistence := by
  intro B _ j n ε hε hε' hn hjn
  set b := Fintype.card B with hb
  have hε₁ : ε ≤ 1 := by nlinarith [mul_nonneg (Nat.cast_nonneg b : (0 : ℝ) ≤ b) hε.le]
  have hnNonneg : (0 : ℝ) < n := by exact_mod_cast hn
  have hjLt6 : ∀ β, (j β : ℝ) + 1 ≤ n := fun β => by exact_mod_cast hjn β
  obtain ⟨hA₁, hAn, hLogPowLe4⟩ := comparison_height_tail_bounds b n hn hε hε₁
  have hParameterBound := exp_div_pow_le_joint_density j n (comparisonHeight b n ε) hjn
  have hA : 0 < comparisonHeight b n ε := by linarith
  have hNuPos6 : 0 < comparisonStep b n ε := div_pos hε hA
  have hNuDef : comparisonStep b n ε = ε / comparisonHeight b n ε := rfl
  set A := comparisonHeight b n ε with hAEq5
  set ν := comparisonStep b n ε with hν
  set c := (GaussianDensities.productWeight j 1 fun _ => (A, 0)) * (ε * ν) ^ b with hc
  have hConstantLeC : gaussianMassFactor b n ε ≤ c := mul_le_mul_of_nonneg_right hParameterBound (by positivity)
  have hConstantPos : 0 < gaussianMassFactor b n ε := by
    have h1 : 0 < Real.exp (-A ^ 2 / 2) / (2 * Real.pi * n) := by positivity
    exact mul_pos (pow_pos h1 _) (pow_pos (mul_pos hε hNuPos6) _)
  have hsum : (∑ β, ((j β : ℝ) + 1)) ≤ b * n := by
    calc (∑ β, ((j β : ℝ) + 1)) ≤ ∑ _β : B, (n : ℝ) := Finset.sum_le_sum fun β _ => hjLt6 β
      _ = b * n := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  set D := ε ^ 2 * (gaussianMassFactor b n ε * (ε * ν) ^ b) with hD
  have hD0 : 0 < D := mul_pos (pow_pos hε 2) (mul_pos hConstantPos (pow_pos (mul_pos hε hNuPos6) _))
  set Y := (b * n : ℝ) / D with hY
  have hYNonneg : 0 ≤ Y := div_nonneg (by positivity) hD0.le
  have hRadiusDef : comparisonRadius b n ε = max (5 * ν) (Real.sqrt Y) := rfl
  have hRadiusPos : 0 < comparisonRadius b n ε := lt_of_lt_of_le (by positivity : (0:ℝ) < 5 * ν) ((le_max_left (5 * ν) (Real.sqrt Y)).trans_eq hRadiusDef.symm)
  have hYLeRadiusSq : Y ≤ comparisonRadius b n ε ^ 2 := by
    have h1 : Real.sqrt Y ≤ comparisonRadius b n ε := (le_max_right (5 * ν) (Real.sqrt Y)).trans_eq hRadiusDef.symm
    have h2 := Real.sq_sqrt hYNonneg
    nlinarith [Real.sqrt_nonneg Y]
  have htail : (∑ β, ((j β : ℝ) + 1)) / comparisonRadius b n ε ^ 2 ≤ ε ^ 2 * (c * (ε * (ε / A)) ^ b) := by
    calc (∑ β, ((j β : ℝ) + 1)) / comparisonRadius b n ε ^ 2 ≤ (b * n : ℝ) / comparisonRadius b n ε ^ 2 :=
          div_le_div_of_nonneg_right hsum (by positivity)
      _ ≤ D := by
          rw [div_le_iff₀ (by positivity)]
          have hDMulY : D * Y = b * n := by rw [hY]; field_simp
          nlinarith
      _ ≤ ε ^ 2 * (c * (ε * (ε / A)) ^ b) := by
          rw [hD, ← hNuDef]
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hConstantLeC (by positivity)) (by positivity)
  have hFiveNu : 5 * (ε / A) ≤ comparisonRadius b n ε := by rw [← hNuDef]; exact (le_max_left (5 * ν) (Real.sqrt Y)).trans_eq hRadiusDef.symm
  have hWitness : 0 < (ν / b) ^ b := by
    rcases Nat.eq_zero_or_pos b with h | h
    · simp [h]
    · positivity
  refine ⟨hA, mul_pos hConstantPos hWitness, fun σ hσ => ?_⟩
  obtain ⟨P, h1, h2, h3, h4, h5, hPConclusion⟩ := exists_scaled_orthogonal_parameters j hε hε' hnNonneg hjLt6 hA₁ hAn hLogPowLe4 hRadiusPos hFiveNu htail σ hσ
  refine ⟨P, h1, h2, h3, h4, h5, le_trans ?_ hPConclusion⟩
  show gaussianMassFactor b n ε * (ν / b) ^ b ≤ c * ((ε / A) / b) ^ b
  rw [← hNuDef]
  exact mul_le_mul_of_nonneg_right hConstantLeC hWitness.le

end ArithmeticCore.E.UniformDimensionBounds
