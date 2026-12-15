/- Reading edition
Relates dual index weights to simplex membership, bounds simplex mass by relative mass,
and shows lattice point counts in simplices match volume times a degree scale up to
relative error O(ε).
-/

module

public import P.CoordinateModels.A.AffineWeightedSystemMassBounds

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
  rw [WittPolynomials.dualIndexWeight, Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp)]
  simp [div_eq_mul_inv]

omit [DecidableEq ι] in
theorem mem_period_points_zero_iff {p : ℕ} {N : ℝ} {a : WittPolynomials.WittMultiIndex dep} :
    a ∈ periodPoints2 (fun β : WittPolynomials.CoordIndex dep => (p : ℝ) ^ β.1.2) 0 0 N ↔
      WittPolynomials.dualIndexWeight p 1 a < N := by
  simp only [periodPoints2, weightedSimplex, Set.mem_ofPred_eq, Pi.zero_apply, zero_mul, Finset.sum_const_zero, le_refl,
    and_true, weighted_degree_one_eq_sum]
  exact and_iff_right fun β => by positivity

theorem region_zero_weights_eq_base {B : Type} [Fintype B] {c : ℝ} (hc : 0 ≤ c) (N : ℝ) :
    weightedSimplex (0 : B → ℝ) c N = simplex B N := by
  ext x
  simp [weightedSimplex, simplex, hc]

variable (S : AffineWeightedSystem dep)

theorem one_le_prime_pow (β : WittPolynomials.CoordIndex dep) : (1 : ℝ) ≤ (S.p : ℝ) ^ β.1.2 :=
  one_le_pow₀ (Nat.one_le_cast.mpr S.hp.out.one_le)

theorem epsilon_le_one : S.P.ε ≤ 1 := by
  nlinarith [S.ok.scaled_card_mul_epsilon_le_one, S.ok.ε_pos,
    (Nat.cast_nonneg _ : (0 : ℝ) ≤ Fintype.card (WittPolynomials.CoordIndex dep))]

theorem card_mul_epsilon_le_hundredth : Fintype.card (WittPolynomials.CoordIndex dep) * S.P.ε ≤ 1 / 100 := by
  linarith [S.ok.scaled_card_mul_epsilon_le_one, S.ok.ε_pos]

theorem base_volume_mass_le_two_rel : S.P.r * volume.real (simplex (WittPolynomials.CoordIndex dep) S.P.N) ≤ 2 * S.X.relativeMass S.P := by
  have h0 : 0 ≤ S.P.r * volume.real (simplex (WittPolynomials.CoordIndex dep) S.P.N) :=
    mul_nonneg S.ok.r_pos.le measureReal_nonneg
  nlinarith [(abs_le.mp S.relativeMass_simplex_error).1, mul_le_mul_of_nonneg_right (card_mul_epsilon_le_hundredth S) h0]

theorem exists_lattice_count_two_sided (dep : ι → ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ S : AffineWeightedSystem dep,
    S.degreeScale * volume.real (simplex (WittPolynomials.CoordIndex dep) S.P.N) ≤
        (periodPoints2 (fun β : WittPolynomials.CoordIndex dep => (S.p : ℝ) ^ β.1.2) 0 0 S.P.N).ncard ∧
      ((periodPoints2 (fun β : WittPolynomials.CoordIndex dep => (S.p : ℝ) ^ β.1.2) 0 0 S.P.N).ncard : ℝ) ≤
        S.degreeScale * ((1 + C * S.P.ε) * volume.real (simplex (WittPolynomials.CoordIndex dep) S.P.N)) := by
  obtain ⟨C, hC, hl⟩ := exists_simplex_expansion_bound (WittPolynomials.CoordIndex dep)
  refine ⟨C * Fintype.card (WittPolynomials.CoordIndex dep), by positivity, fun S =>
    ⟨scaled_volume_le_ncard_points (one_le_prime_pow S) (fun _ => le_rfl) 0 S.P.N, ?_⟩⟩
  have h1 := ncard_points_le_scaled_volume (τ := 0) (one_le_prime_pow S) (fun _ => ⟨le_rfl, zero_le_one⟩) 0 S.P.N
  rw [region_zero_weights_eq_base (c := 0 + (Fintype.card (WittPolynomials.CoordIndex dep) : ℝ)) (by positivity)] at h1
  have hx : (Fintype.card (WittPolynomials.CoordIndex dep) : ℝ) / S.P.N ≤
      Fintype.card (WittPolynomials.CoordIndex dep) * S.P.ε := by
    rw [div_le_iff₀ S.N_pos, mul_assoc, ← S.ok.delta_eq_eps_mul_N]
    exact le_mul_of_one_le_right (Nat.cast_nonneg _) (by linarith [S.eight_le_delta])
  obtain ⟨hlip, -⟩ := hl S.P.N _ S.N_pos (Nat.cast_nonneg _)
    ((div_le_one S.N_pos).mp (hx.trans ((card_mul_epsilon_le_hundredth S).trans (by norm_num))))
  refine h1.trans (mul_le_mul_of_nonneg_left (hlip.trans
    (mul_le_mul_of_nonneg_right ?_ measureReal_nonneg)) S.degreeScale_pos.le)
  nlinarith [mul_le_mul_of_nonneg_left hx hC]

theorem exists_shrunk_lattice_count_lower (dep : ι → ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ S : AffineWeightedSystem dep, ∃ V' : ℝ,
    S.degreeScale * V' ≤ (periodPoints2 (fun β : WittPolynomials.CoordIndex dep => (S.p : ℝ) ^ β.1.2) 0 0
        (S.P.N - 4 * Fintype.card (WittPolynomials.CoordIndex dep) * S.P.Δ)).ncard ∧ 0 ≤ V' ∧
      V' ≤ volume.real (simplex (WittPolynomials.CoordIndex dep) S.P.N) ∧
        (1 - C * S.P.ε) * volume.real (simplex (WittPolynomials.CoordIndex dep) S.P.N) ≤ V' := by
  obtain ⟨C, hC, hl⟩ := exists_simplex_expansion_bound (WittPolynomials.CoordIndex dep)
  refine ⟨8 * Fintype.card (WittPolynomials.CoordIndex dep) * C, by positivity, fun S => ?_⟩
  have hs' : 4 * (Fintype.card (WittPolynomials.CoordIndex dep) : ℝ) * S.P.Δ =
      4 * (Fintype.card (WittPolynomials.CoordIndex dep) * S.P.ε) * S.P.N := by rw [S.ok.delta_eq_eps_mul_N]; ring
  generalize 4 * (Fintype.card (WittPolynomials.CoordIndex dep) : ℝ) * S.P.Δ = s at hs' ⊢
  have hN := S.N_pos
  have hu : 0 ≤ (Fintype.card (WittPolynomials.CoordIndex dep) : ℝ) * S.P.ε :=
    mul_nonneg (Nat.cast_nonneg _) S.ok.ε_pos.le
  have hb := card_mul_epsilon_le_hundredth S
  have hs0 : 0 ≤ s := by rw [hs']; positivity
  have hsN : s ≤ S.P.N / 2 := by nlinarith [mul_le_mul_of_nonneg_right hb hN.le]
  obtain ⟨hlip, -⟩ := hl (S.P.N - s) s (by linarith) hs0 (by linarith)
  rw [sub_add_cancel] at hlip
  refine ⟨volume.real (simplex _ (S.P.N - s)), scaled_volume_le_ncard_points (one_le_prime_pow S) (fun _ => le_rfl) 0 _,
    measureReal_nonneg, weightedSimplex_volume_mono le_rfl (by linarith), ?_⟩
  have hx : s / (S.P.N - s) ≤ 8 * (Fintype.card (WittPolynomials.CoordIndex dep) * S.P.ε) := by
    rw [div_le_iff₀ (by linarith)]
    nlinarith [mul_le_mul_of_nonneg_left hb (mul_nonneg hu hN.le)]
  have hW : volume.real (simplex (WittPolynomials.CoordIndex dep) (S.P.N - s)) ≤
      volume.real (simplex (WittPolynomials.CoordIndex dep) S.P.N) :=
    weightedSimplex_volume_mono le_rfl (by linarith)
  have h1 := mul_le_mul_of_nonneg_left hx hC
  have h2 : 0 ≤ C * (8 * (Fintype.card (WittPolynomials.CoordIndex dep) * S.P.ε)) := by positivity
  nlinarith [mul_le_mul_of_nonneg_right h1 (measureReal_nonneg (μ := volume)
      (s := simplex (WittPolynomials.CoordIndex dep) (S.P.N - s))), mul_le_mul_of_nonneg_left hW h2]

end AuxiliaryTheory.CoordinateModels.AuxiliaryEstimate.LatticePointCounting
