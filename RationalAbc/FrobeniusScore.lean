import RationalAbc.ProjectiveScoreBounds
import Mathlib.Algebra.Polynomial.Expand
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Tactic.FieldSimp

/-!
# A Frobenius competitor for the polynomial score

At scale q = p^e the quotient X^q fixes every point of the prime
projective line. Its agreement order is q at every node, including
infinity. With constant even weight a this gives the exact score
k min(a, 2q − a) − 2q, where k is the number of nodes.

We compute the limit after dividing by q, without assuming this
competitor is optimal.

Reading edition of Alpöge–Anonymous–Claude, project 11.
-/

open Polynomial Filter Topology
open scoped NNReal
noncomputable section

namespace RationalAbcReading.Preliminary.Exchange.ProjectiveScore

variable {p : ℕ} [Fact p.Prime]

-- Project 11 · P.M90542 · lines 14–21
theorem C_pow_prime_pow (v : ZMod p) (i : ℕ) : (C v : (ZMod p)[X]) ^ p ^ i = C v := by
  rw [← C_pow, ZMod.pow_card_pow]

theorem targetEquation_pow_prime_pow (v : OnePoint (ZMod p)) (f g : (ZMod p)[X]) (i : ℕ) :
    targetEquation v (f ^ p ^ i) (g ^ p ^ i) = targetEquation v f g ^ p ^ i := by
  induction v using OnePoint.rec with
  | infty => rfl
  | coe v => rw [targetEquation_coe, targetEquation_coe, sub_pow_char_pow, mul_pow, C_pow_prime_pow]

-- Project 11 · P.M90542 · lines 136–155
theorem score_frobenius (a e : ℕ) (N : Finset (OnePoint (ZMod p))) :
    score (fun _ => a) N 1 (X ^ p ^ e) = N.card * min (a : ℤ) (2 * p ^ e - a) - 2 * p ^ e := by
  have hq : p ^ e ≠ 0 := pow_ne_zero _ (Fact.out : p.Prime).ne_zero
  have hD : pairDegree (1 : (ZMod p)[X]) (X ^ p ^ e) = p ^ e := by simp [pairDegree]
  have ho : ∀ v : OnePoint (ZMod p), pointOrder v (p ^ e) (targetEquation v 1 (X ^ p ^ e)) = p ^ e := by
    intro v
    induction v using OnePoint.rec with
    | infty => simp
    | coe v =>
      rw [pointOrder_coe, targetEquation_coe, mul_one, ← C_pow_prime_pow v e, ← sub_pow_char_pow, rootMultiplicity_X_sub_C_pow]
  rw [score_of_positive_degree a N isCoprime_one_left (by rwa [hD]), hD]
  simp [ho]

theorem projectiveMap_frobenius (e : ℕ) : projectiveMap (1 : (ZMod p)[X]) (X ^ p ^ e) = id := by
  have hD : pairDegree (1 : (ZMod p)[X]) (X ^ p ^ e) = p ^ e := by simp [pairDegree]
  funext s
  induction s using OnePoint.rec with
  | infty => simp [projectiveMap, hD, ratio, coeff_one, (Fact.out : p.Prime).ne_zero]
  | coe v => simp [projectiveMap, ratio, ZMod.pow_card_pow]

-- Project 11 · P.M21198 · lines 14–32
def roundedWeight (p : ℕ) (ω : ℝ≥0) (e : ℕ) : ℕ := 2 * ⌊(p : ℝ≥0) ^ e * ω / 2⌋₊

theorem evenWeight_const (p : ℕ) (ω : ℝ≥0) (e : ℕ) : evenWeight p (fun _ => ω) e = fun _ => roundedWeight p ω e := rfl

theorem roundedWeight_even (p : ℕ) (ω : ℝ≥0) (e : ℕ) : Even (roundedWeight p ω e) := even_two_mul _

theorem roundedWeight_le (p : ℕ) (ω : ℝ≥0) (e : ℕ) : (roundedWeight p ω e : ℝ) ≤ p ^ e * ω := by
  have h : ((⌊(p : ℝ≥0) ^ e * ω / 2⌋₊ : ℝ≥0) : ℝ) ≤ ((p : ℝ≥0) ^ e * ω / 2 : ℝ≥0) :=
    NNReal.coe_le_coe.2 (Nat.floor_le zero_le)
  rw [roundedWeight]
  push_cast at h ⊢
  linarith

theorem lt_roundedWeight_add_two (p : ℕ) (ω : ℝ≥0) (e : ℕ) : (p : ℝ) ^ e * ω < roundedWeight p ω e + 2 := by
  have h : (((p : ℝ≥0) ^ e * ω / 2 : ℝ≥0) : ℝ) < ((⌊(p : ℝ≥0) ^ e * ω / 2⌋₊ + 1 : ℝ≥0) : ℝ) :=
    NNReal.coe_lt_coe.2 (Nat.lt_floor_add_one _)
  rw [roundedWeight]
  push_cast at h ⊢
  linarith

-- Project 11 · P.M21198 · lines 36–48 and P.M54024 · lines 47, 97–99
theorem scale_pos (e : ℕ) : (0 : ℝ) < (p : ℝ) ^ e := pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) e

theorem tendsto_div_scale (c : ℝ) : Tendsto (fun e : ℕ => c / (p : ℝ) ^ e) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt (Nat.one_lt_cast.2 (Fact.out : p.Prime).one_lt))

theorem tendsto_roundedWeight (ω : ℝ≥0) : Tendsto (fun e => (roundedWeight p ω e : ℝ) / (p : ℝ) ^ e) atTop (𝓝 ω) := by
  have lower : Tendsto (fun e : ℕ => (ω : ℝ) - 2 / (p : ℝ) ^ e) atTop (𝓝 ω) := by
    simpa using (tendsto_div_scale (p := p) 2).const_sub (ω : ℝ)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le lower tendsto_const_nhds (fun e => ?_) fun e => ?_
  · rw [sub_le_iff_le_add, ← add_div, le_div_iff₀ (scale_pos e)]
    linarith [lt_roundedWeight_add_two p ω e]
  · rw [div_le_iff₀ (scale_pos e)]
    linarith [roundedWeight_le p ω e]

-- Project 11 · P.M21198 · lines 65–75
/-- Rounding loses strictly less than two units per node. Its effect
disappears after division by p^e. -/
theorem tendsto_frobenius_score (N : Finset (OnePoint (ZMod p))) (ω : ℝ≥0) :
    Tendsto (fun e => (score (evenWeight p (fun _ => ω) e) N 1 (X ^ p ^ e) : ℝ) / p ^ e)
      atTop (𝓝 (N.card * min (ω : ℝ) (2 - ω) - 2)) := by
  have hl := tendsto_roundedWeight (p := p) ω
  refine (((hl.min (hl.const_sub 2)).const_mul (N.card : ℝ)).sub_const 2).congr fun e => ?_
  have hq := scale_pos (p := p) e
  rw [evenWeight_const, score_frobenius]
  push_cast
  rw [sub_div, mul_div_assoc, ← min_div_div_right hq.le, sub_div, mul_div_cancel_right₀ _ hq.ne']

end RationalAbcReading.Preliminary.Exchange.ProjectiveScore
