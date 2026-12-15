import RationalAbc.NodeResponse
import RationalAbc.ThreeNodeScore

/-!
# The gain for three nodes

For three nodes the Frobenius competitor gives 4 − 3ω in the
interval [1, 4/3]. Away from every strict window
2 p^i < 3ω < 4 p^i, the gain is at most 3ω/5.

There is a rounding issue. Scaling ω by p^e and rounding down to
an even integer a can move a weight into a window. Its distance
from the upper endpoint, measured as 4 p^j − 3a, is then at most
six. Division by p^e removes this fixed error.

Reading edition of Alpöge–Anonymous–Claude, project 11, P.M21198.
The rounding lemmas and active interval are in FrobeniusScore
and NodeResponse.
-/

open Polynomial Filter Topology
open scoped NNReal
noncomputable section

namespace RationalAbcReading.Preliminary.Exchange.ProjectiveScore

variable {p : ℕ} [Fact p.Prime] (N : Finset (OnePoint (ZMod p))) (ω : ℝ≥0)

-- Project 11 · P.M21198 · lines 52–54
theorem exists_const_maximizers : ∃ f g : ℕ → (ZMod p)[X], ∀ e, Maximizes (fun _ => roundedWeight p ω e) N (f e) (g e) := by
  choose f g h using fun e => exists_nonnegative_maximizer (fun _ => roundedWeight p ω e) (fun _ => roundedWeight_even p ω e) N
  exact ⟨f, g, fun e => (h e).1⟩
-- Project 11 · P.M21198 · lines 118–136
theorem gain_three_upper_interval (h3 : N.card = 3) (h₁ : 1 ≤ ω) (h₂ : 3 * ω ≤ 4) : (gain N ω : ℝ) = 4 - 3 * ω := by
  have h₁' : (1 : ℝ) ≤ ω := h₁
  have h₂' : 3 * (ω : ℝ) ≤ 4 := by exact_mod_cast h₂
  have huv : (1 : ℝ≥0) < 4 / 3 := by
    rw [← NNReal.coe_lt_coe]
    norm_num
  have hv : ω ≤ 4 / 3 := by
    rw [← NNReal.coe_le_coe]
    push_cast
    linarith
  rw [gain_on_closure N ω huv (fun x hx => ?_) ⟨h₁, hv⟩, min_eq_right (by linarith), h3]
  · push_cast
    ring
  have hx₁ : (1 : ℝ) < x := hx.1
  have hx₂ : (x : ℝ) < (4 / 3 : ℝ≥0) := hx.2
  push_cast at hx₂
  rw [min_eq_right (by linarith), h3]
  push_cast
  linarith

-- Project 11 · P.M21198 · lines 138–147
/-- Shift a rounded scale j back by e to test the original real weight
against the excluded window at the integer exponent j − e. -/
theorem rounded_window_bound (h : ∀ i : ℤ, ¬ (2 * (p : ℝ) ^ i < 3 * ω ∧ 3 * (ω : ℝ) < 4 * (p : ℝ) ^ i)) {e j : ℕ}
    (hj : 2 * p ^ j < 3 * roundedWeight p ω e) : 4 * (p : ℝ) ^ j - 3 * roundedWeight p ω e ≤ 6 := by
  have hq := scale_pos (p := p) e
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  have hj' : 2 * (p : ℝ) ^ j < 3 * roundedWeight p ω e := by exact_mod_cast hj
  have hw := h (j - e)
  rw [zpow_sub₀ hp, zpow_natCast, zpow_natCast, ← mul_div_assoc, ← mul_div_assoc, div_lt_iff₀ hq,
    lt_div_iff₀ hq, not_and, not_lt] at hw
  have := hw (by linarith [roundedWeight_le p ω e])
  linarith [lt_roundedWeight_add_two p ω e]

-- Project 11 · P.M21198 · lines 149–161
theorem gain_outside_windows (h3 : N.card = 3)
    (h : ∀ i : ℤ, ¬ (2 * (p : ℝ) ^ i < 3 * ω ∧ 3 * (ω : ℝ) < 4 * (p : ℝ) ^ i)) : (gain N ω : ℝ) ≤ 3 * ω / 5 := by
  refine gain_upper N ω (c := 6) fun e f g hfg => ?_
  have hle := roundedWeight_le p ω e
  rcases score_le_or_frobenius (roundedWeight p ω e) h3 hfg with hb | ⟨j, rfl, hj, -⟩
  · have : 5 * (score (fun _ => roundedWeight p ω e) N f g : ℝ) ≤ 3 * roundedWeight p ω e := by exact_mod_cast hb
    linarith
  · have hb := (score_monomial_le (roundedWeight p ω e) h3 (pow_ne_zero j (Fact.out : p.Prime).ne_zero) hfg).trans
      (min_le_right _ _)
    have hb' : (score (fun _ => roundedWeight p ω e) N f (f * X ^ p ^ j) : ℝ) ≤ 4 * (p : ℝ) ^ j - 3 * roundedWeight p ω e := by
      exact_mod_cast hb
    have h0 : 0 ≤ 3 * (ω : ℝ) / 5 * p ^ e := by positivity
    linarith [rounded_window_bound ω h hj]

-- Project 11 · P.M21198 · lines 163–170
/-- At positive limiting gain the selected map is realized by an actual
positive scorer with even integer weight. -/
theorem exists_positive_representative (h : 0 < gain N ω) : ∃ (a : ℕ) (f g : (ZMod p)[X]), Even a ∧ IsCoprime f g ∧
    0 < score (fun _ => a) N f g ∧ projectiveMap f g = selected N ω := by
  obtain ⟨f, g, hfg⟩ := exists_const_maximizers N ω
  obtain ⟨hlim, stable⟩ := maximizing_sequence_spec N (fun _ => ω) f g hfg
  have hpos := hlim.eventually (lt_mem_nhds (show (0 : ℝ) < gain N ω from h))
  obtain ⟨e, he₁, he₂⟩ := (hpos.and (stable h)).exists
  refine ⟨roundedWeight p ω e, f e, g e, roundedWeight_even p ω e, (hfg e).1, ?_, he₂⟩
  exact_mod_cast (div_pos_iff_of_pos_right (scale_pos e)).1 he₁

end RationalAbcReading.Preliminary.Exchange.ProjectiveScore
