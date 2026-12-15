/- Reading edition
Compares the number of multi-indices with weighted degree below N against the volume of
the corresponding real region, giving matching upper and lower bounds up to a factor 1 ±
Cε, including a shrunk region.
-/

module

public import P.CoordinateModels.W.WeightedWittBlocksAndLeadingTerms

@[expose] public section

open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.CoordinateModels.AuxiliaryEstimate.LatticePointCounting
open FiniteRankModel SubmoduleModel

variable {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ}

omit [DecidableEq ι] in
theorem weighted_degree_one_eq_sum (p : ℕ) (a : WittPolynomials.WittMultiIndex dep) :
    WittPolynomials.dualIndexWeight p 1 a = ∑ β, (a β : ℝ) / (p : ℝ) ^ β.1.2 := by
  rw [WittPolynomials.dualIndexWeight, Finsupp.weight_eq_sum]
  exact Finset.sum_congr rfl fun β _ => by rw [nsmul_eq_mul, Pi.one_apply, mul_one_div]

omit [DecidableEq ι] in
theorem mem_period_points_zero_iff {p : ℕ} {N : ℝ} {a : WittPolynomials.WittMultiIndex dep} :
    a ∈ periodPoints2 (fun β : WittPolynomials.CoordIndex dep => (p : ℝ) ^ β.1.2) 0 0 N ↔ WittPolynomials.dualIndexWeight p 1 a < N := by
  rw [weighted_degree_one_eq_sum]
  refine ⟨fun h => h.2.1, fun h => ⟨fun β => by positivity, h, ?_⟩⟩
  simp

theorem region_zero_weights_eq_base {B : Type} [Fintype B] {c : ℝ} (hc : 0 ≤ c) (N : ℝ) : weightedSimplex (0 : B →
    ℝ) c N = simplex B N := by
  ext x
  simp [simplex, weightedSimplex, hc]

variable (S : AffineWeightedSystem dep)

theorem one_le_prime_pow (β : WittPolynomials.CoordIndex dep) : (1 : ℝ) ≤ (S.p : ℝ) ^ β.1.2 :=
  one_le_pow₀ (Nat.one_le_cast.2 S.hp.out.pos)

theorem epsilon_le_one : S.P.ε ≤ 1 := by
  have h := S.ok.scaled_card_mul_epsilon_le_one
  have hb : (0 : ℝ) ≤ Fintype.card (WittPolynomials.CoordIndex dep) * S.P.ε := mul_nonneg (Nat.cast_nonneg _) S.ok.ε_pos.le
  nlinarith [S.ok.ε_pos]

theorem card_mul_epsilon_le_hundredth : Fintype.card (WittPolynomials.CoordIndex dep) * S.P.ε ≤ 1 / 100 := by
  nlinarith [S.ok.scaled_card_mul_epsilon_le_one, S.ok.ε_pos]

theorem base_volume_mass_le_two_rel : S.P.r * volume.real (simplex (WittPolynomials.CoordIndex dep) S.P.N) ≤
    2 * S.X.relativeMass S.P := by
  have h := (abs_le.1 S.relativeMass_simplex_error).1
  have h₀ : 0 ≤ S.P.r * volume.real (simplex (WittPolynomials.CoordIndex dep) S.P.N) := mul_nonneg S.ok.r_pos.le measureReal_nonneg
  have h₁ := mul_le_mul_of_nonneg_right (card_mul_epsilon_le_hundredth S) h₀
  nlinarith

theorem exists_lattice_count_two_sided (dep : ι → ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ S : AffineWeightedSystem dep,
    S.degreeScale * volume.real (simplex (WittPolynomials.CoordIndex dep) S.P.N) ≤
        (periodPoints2 (fun β : WittPolynomials.CoordIndex dep => (S.p : ℝ) ^ β.1.2) 0 0 S.P.N).ncard ∧
      ((periodPoints2 (fun β : WittPolynomials.CoordIndex dep => (S.p : ℝ) ^ β.1.2) 0 0 S.P.N).ncard : ℝ) ≤
        S.degreeScale * ((1 + C * S.P.ε) * volume.real (simplex (WittPolynomials.CoordIndex dep) S.P.N)) := by
  obtain ⟨C, hC, distBound2⟩ := exists_simplex_expansion_bound (WittPolynomials.CoordIndex dep)
  set b : ℝ := ((Fintype.card (WittPolynomials.CoordIndex dep) : ℕ) : ℝ)
  have hNonneg6 : 0 ≤ b := Nat.cast_nonneg _
  refine ⟨C * b, mul_nonneg hC hNonneg6, fun S => ⟨scaled_volume_le_ncard_points (one_le_prime_pow S) (fun _ => le_rfl) 0 _, ?_⟩⟩
  have hN := S.N_pos
  have hΔ : 8 ≤ S.P.ε * S.P.N := S.ok.delta_eq_eps_mul_N ▸ S.eight_le_delta
  have hDivNLeMulEps : b / S.P.N ≤ b * S.P.ε := by
    rw [div_le_iff₀ hN]
    nlinarith
  have hbLeN : b ≤ S.P.N := by
    have := (div_le_iff₀ hN).1 (hDivNLeMulEps.trans (card_mul_epsilon_le_hundredth S))
    linarith
  refine (ncard_points_le_scaled_volume (one_le_prime_pow S) (τ := 0) (fun _ => ⟨le_rfl, zero_le_one⟩) 0 _).trans ?_
  rw [region_zero_weights_eq_base (by positivity)]
  refine mul_le_mul_of_nonneg_left ((distBound2 _ _ hN hNonneg6 hbLeN).1.trans ?_) S.degreeScale_pos.le
  rw [mul_assoc]
  gcongr

theorem exists_shrunk_lattice_count_lower (dep : ι → ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ S : AffineWeightedSystem dep, ∃ V' : ℝ,
    S.degreeScale * V' ≤ (periodPoints2 (fun β : WittPolynomials.CoordIndex dep => (S.p : ℝ) ^ β.1.2) 0 0
        (S.P.N - 4 * Fintype.card (WittPolynomials.CoordIndex dep) * S.P.Δ)).ncard ∧ 0 ≤ V' ∧
      V' ≤ volume.real (simplex (WittPolynomials.CoordIndex dep) S.P.N) ∧ (1 - C * S.P.ε) * volume.real (simplex
          (WittPolynomials.CoordIndex dep) S.P.N) ≤ V' := by
  obtain ⟨C, hC, distBound2⟩ := exists_simplex_expansion_bound (WittPolynomials.CoordIndex dep)
  set b : ℝ := ((Fintype.card (WittPolynomials.CoordIndex dep) : ℕ) : ℝ)
  have hNonneg6 : 0 ≤ b := Nat.cast_nonneg _
  refine ⟨C * (8 * b), by positivity, fun S => ?_⟩
  set s := 4 * b * S.P.Δ with hs
  have hN := S.N_pos
  have hε := S.ok.ε_pos
  have hs' : s = 4 * (b * S.P.ε) * S.P.N := by rw [hs, S.ok.delta_eq_eps_mul_N]; ring
  have hs0 : 0 ≤ s := by rw [hs']; positivity
  have hsN : s ≤ S.P.N / 2 := by rw [hs']; nlinarith [card_mul_epsilon_le_hundredth S]
  have hN' : 0 < S.P.N - s := by linarith
  have hle : volume.real (simplex (WittPolynomials.CoordIndex dep) (S.P.N - s)) ≤ volume.real (simplex
      (WittPolynomials.CoordIndex dep) S.P.N) :=
    weightedSimplex_volume_mono le_rfl (by linarith)
  refine ⟨volume.real (simplex (WittPolynomials.CoordIndex dep) (S.P.N - s)), scaled_volume_le_ncard_points
      (one_le_prime_pow S) (fun _ => le_rfl) 0 _,
    measureReal_nonneg, hle, ?_⟩
  have h := (distBound2 _ s hN' hs0 (by linarith)).1
  rw [sub_add_cancel] at h
  have hq : s / (S.P.N - s) ≤ 8 * b * S.P.ε := by
    rw [div_le_iff₀ hN']
    have : 8 * b * S.P.ε * (S.P.N / 2) ≤ 8 * b * S.P.ε * (S.P.N - s) := by gcongr; linarith
    linarith
  have h' : C * (s / (S.P.N - s)) * volume.real (simplex (WittPolynomials.CoordIndex dep) (S.P.N - s)) ≤
      C * (8 * b * S.P.ε) * volume.real (simplex (WittPolynomials.CoordIndex dep) S.P.N) := by gcongr
  linarith

end AuxiliaryTheory.CoordinateModels.AuxiliaryEstimate.LatticePointCounting
