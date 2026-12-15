import RationalAbc.ScoreSelection
import RationalAbc.ProfileResponse

/-!
# The scalar response for a constant node weight

Give every node the same real weight ω. When k is positive and
2/k < ω ≤ 1, the Frobenius competitor has positive limiting score.
Hence it identifies both the gain kω − 2 and the identity map.
For k > 2 continuity gives the boundary value. With two nodes,
the sole active weight is ω = 1 and the two-node bound gives zero.

Reading edition of Alpöge–Anonymous–Claude, project 11.
-/

open Polynomial Filter Topology
open scoped NNReal
noncomputable section

namespace RationalAbcReading.Preliminary.Exchange.ProjectiveScore

variable {p : ℕ} [Fact p.Prime] (N : Finset (OnePoint (ZMod p))) (ω : ℝ≥0)

-- Project 11 · P.M34018 · lines 58–87
theorem gain_le : gain N ω ≤ N.card * ω := by
  simpa [nsmul_eq_mul] using limitingGain_le N (fun _ => ω)

theorem gain_lip (ω' : ℝ≥0) : |(gain N ω : ℝ) - gain N ω'| ≤ N.card * |(ω : ℝ) - ω'| := by
  simpa [nsmul_eq_mul] using limitingGain_lipschitz N (fun _ => ω) (fun _ => ω')

theorem gain_switch (ω' : ℝ≥0) (h : selected N ω ≠ selected N ω') :
    min (gain N ω) (gain N ω') = 0 ∨ (gain N ω : ℝ) + gain N ω' ≤ N.card * |(ω : ℝ) - ω'| := by
  simpa [nsmul_eq_mul] using limitingMap_switch N (fun _ => ω) (fun _ => ω') h

-- P.M21198 · lines 56–63. Use the general maximizing sequence at constant weight.
theorem gain_upper {b c : ℝ} (h : ∀ (e : ℕ) (f g : (ZMod p)[X]), IsCoprime f g →
    (score (fun _ => roundedWeight p ω e) N f g : ℝ) ≤ b * p ^ e + c) : (gain N ω : ℝ) ≤ b := by
  obtain ⟨f, g, hfg⟩ := exists_maximizing_sequence (fun _ => ω) N
  have hb : Tendsto (fun e : ℕ => b + c / (p : ℝ) ^ e) atTop (𝓝 b) := by
    simpa using (tendsto_div_scale (p := p) c).const_add b
  refine le_of_tendsto_of_tendsto' (maximizing_sequence_spec N (fun _ => ω) f g hfg).1 hb fun e => ?_
  rw [div_le_iff₀ (scale_pos e), add_mul, div_mul_cancel₀ _ (scale_pos e).ne']
  exact h e _ _ (hfg e).1

-- Project 11 · P.M21198 · lines 65–75
theorem positive_frobenius (h : 0 < N.card * min (ω : ℝ) (2 - ω) - 2) :
    (gain N ω : ℝ) = N.card * min (ω : ℝ) (2 - ω) - 2 ∧ selected N ω = id := by
  have hid : projectiveMap (1 : (ZMod p)[X]) X = id := by
    simpa using projectiveMap_frobenius (p := p) 0
  rw [← hid]
  refine positive_expansion N (fun _ => ω) isCoprime_one_left h ?_
  simpa only [map_one, expand_X] using tendsto_frobenius_score N ω

-- Project 11 · P.M21198 · lines 77–87
theorem gain_continuous : Continuous fun x : ℝ≥0 => (gain N x : ℝ) := by
  refine (LipschitzWith.of_dist_le_mul (K := N.card) fun x y => ?_).continuous
  simpa [Real.dist_eq, NNReal.dist_eq] using gain_lip N x y

theorem gain_on_closure {u v : ℝ≥0} (huv : u < v)
    (h : ∀ x ∈ Set.Ioo u v, 0 < N.card * min (x : ℝ) (2 - x) - 2) (hω : ω ∈ Set.Icc u v) :
    (gain N ω : ℝ) = N.card * min (ω : ℝ) (2 - ω) - 2 := by
  have closed : IsClosed {x : ℝ≥0 | (gain N x : ℝ) = N.card * min (x : ℝ) (2 - x) - 2} :=
    isClosed_eq (gain_continuous N) (by fun_prop)
  rw [← closure_Ioo huv.ne] at hω
  refine closed.closure_subset_iff.2 (fun x hx => ?_) hω
  change (gain N x : ℝ) = _
  exact (positive_frobenius N x (h x hx)).1

-- Project 11 · P.M21198 · lines 89–116
theorem gain_two_nodes (h2 : N.card = 2) : (gain N ω : ℝ) = 0 := by
  refine le_antisymm (gain_upper N ω (c := 0) fun e f g h => ?_) (NNReal.coe_nonneg _)
  simpa using score_two_nodes_le_zero (roundedWeight p ω e) h2 h

theorem gain_active (h₁ : 2 ≤ (N.card : ℝ) * ω) (h₂ : ω ≤ 1) :
    (gain N ω : ℝ) = N.card * ω - 2 := by
  have h₂' : (ω : ℝ) ≤ 1 := h₂
  have hk : (2 : ℝ) ≤ N.card := h₁.trans (mul_le_of_le_one_right (Nat.cast_nonneg _) h₂')
  rcases hk.eq_or_lt with hk | hk
  · rw [gain_two_nodes N ω (by exact_mod_cast hk.symm)]
    rw [← hk] at h₁ ⊢
    linarith
  have pos : (0 : ℝ) < N.card := by linarith
  have huv : (2 / N.card : ℝ≥0) < 1 := by
    rw [← NNReal.coe_lt_coe]
    push_cast
    rwa [div_lt_one pos]
  have hu : (2 / N.card : ℝ≥0) ≤ ω := by
    rw [← NNReal.coe_le_coe]
    push_cast
    rwa [div_le_iff₀' pos]
  rw [gain_on_closure N ω huv (fun x hx => ?_) ⟨hu, h₂⟩, min_eq_left (by linarith)]
  have hx₁ : ((2 / N.card : ℝ≥0) : ℝ) < x := hx.1
  have hx₂ : (x : ℝ) < 1 := hx.2
  push_cast at hx₁
  rw [div_lt_iff₀' pos] at hx₁
  rw [min_eq_left (by linarith)]
  linarith

/-- The four scalar laws now follow from the polynomial optimization
problem for any finite set of projective nodes over the prime field. -/
def response : ScalarResponse N.card (OnePoint (ZMod p)) where
  gain := gain N
  direction := selected N
  bound := gain_le N
  lip := gain_lip N
  switch := gain_switch N
  active x h₁ h₂ := by
    have eq := gain_active N x h₁ h₂
    refine ⟨eq, fun h => (positive_frobenius N x ?_).2⟩
    have hx : (x : ℝ) ≤ 1 := h₂
    rw [min_eq_left (by linarith), ← eq]
    exact NNReal.coe_pos.2 h

end RationalAbcReading.Preliminary.Exchange.ProjectiveScore
