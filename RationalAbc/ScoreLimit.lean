import RationalAbc.ScoreExpansion
import RationalAbc.FrobeniusScore
import Mathlib.Topology.MetricSpace.Cauchy
import Mathlib.Algebra.BigOperators.Field
/-!
# Convergence and stabilization for arbitrary node weights

Round each scaled weight down to an even integer, maximize the
score and divide by the scale p^e. To compare two scales, expand
an old maximizer to the new scale. The normalized scores then
differ by at most the sum of the normalized weight errors.

That estimate makes the maxima Cauchy. If the limit is positive,
choose one scale where the normalized score exceeds the rounding
error. Every sufficiently late expansion of that pair has positive
score, hence gives the same projective map as every new maximizer.

Reading edition of Alpöge–Anonymous–Claude, project 11, P.M54024.
The scale positivity and constant-over-scale limit at lines 47 and
97–99 are shared with FrobeniusScore.
-/

open Filter Topology Polynomial
open scoped NNReal
noncomputable section

namespace RationalAbcReading.Preliminary.Exchange.ProjectiveScore

variable {p : ℕ} [Fact p.Prime] {N : Finset (OnePoint (ZMod p))} {a a' : OnePoint (ZMod p) → ℕ}
  {f g : (ZMod p)[X]}

section PrimePowers
-- Project 11 · P.M54024 · lines 16–43
theorem score_expand_pow (a : OnePoint (ZMod p) → ℕ) (N : Finset (OnePoint (ZMod p))) (f g : (ZMod p)[X])
    (j : ℕ) : score (fun v => p ^ j * a v) N (expand _ (p ^ j) f) (expand _ (p ^ j) g) =
      p ^ j * score a N f g := by
  induction j with
  | zero => simp
  | succ j ih =>
    have h := score_expand_prime (fun v => p ^ j * a v) N (expand _ (p ^ j) f) (expand _ (p ^ j) g)
    simp only [expand_expand, ← mul_assoc, ← pow_succ', ih] at h
    exact h

theorem projectiveMap_expand_pow (f g : (ZMod p)[X]) (j : ℕ) :
    projectiveMap (expand _ (p ^ j) f) (expand _ (p ^ j) g) = projectiveMap f g := by
  induction j with
  | zero => simp
  | succ j ih => rw [pow_succ', ← expand_expand, ← expand_expand, projectiveMap_expand_prime, ih]

theorem maximizes_expand_pow (ha : ∀ v, Even (a v)) (h : Maximizes a N f g) (j : ℕ) :
    Maximizes (fun v => p ^ j * a v) N (expand _ (p ^ j) f) (expand _ (p ^ j) g) := by
  induction j with
  | zero => simpa using h
  | succ j ih =>
    have h := maximizes_expand_prime (fun v => (ha v).mul_left (p ^ j)) ih
    simp only [expand_expand, ← mul_assoc, ← pow_succ'] at h
    exact h

theorem maxScore_scaled (ha : ∀ v, Even (a v)) (j : ℕ) : maxScore (fun v => p ^ j * a v) N = p ^ j * maxScore a N := by
  obtain ⟨f, g, h, -⟩ := exists_nonnegative_maximizer a ha N
  rw [maxScore_eq (maximizes_expand_pow ha h j), score_expand_pow, maxScore_eq h]

end PrimePowers

section Comparison

-- Project 11 · P.M54024 · lines 49–74
theorem normalize_comparison {x y : ℤ} {e j : ℕ}
    (h : |x - p ^ j * y| ≤ ∑ v ∈ N, |(a' v : ℤ) - ((p ^ j * a v : ℕ) : ℤ)|) :
    |(x : ℝ) / p ^ (e + j) - y / p ^ e| ≤ ∑ v ∈ N, |(a' v : ℝ) / p ^ (e + j) - a v / p ^ e| := by
  have he := scale_pos (p := p) e
  have hj := scale_pos (p := p) j
  have hs : ∀ s t : ℝ, |s / p ^ (e + j) - t / p ^ e| = |s - p ^ j * t| / p ^ (e + j) := fun s t => by
    rw [← abs_of_pos (scale_pos (p := p) (e + j)), ← abs_div, abs_of_pos (scale_pos (p := p) (e + j)), pow_add]
    congr 1
    field_simp
  simp only [hs, ← Finset.sum_div]
  refine div_le_div_of_nonneg_right ?_ (scale_pos _).le
  exact_mod_cast h

theorem compare_maxScore (ha : ∀ v, Even (a v)) (ha' : ∀ v, Even (a' v)) (e j : ℕ) :
    |(maxScore a' N : ℝ) / p ^ (e + j) - maxScore a N / p ^ e| ≤
      ∑ v ∈ N, |(a' v : ℝ) / p ^ (e + j) - a v / p ^ e| := by
  refine normalize_comparison ?_
  rw [← maxScore_scaled ha j]
  exact maxScore_lipschitz ha' fun v => (ha v).mul_left _

theorem compare_expanded (a a' : OnePoint (ZMod p) → ℕ) (f g : (ZMod p)[X]) (e j : ℕ) :
    |(score a' N (expand _ (p ^ j) f) (expand _ (p ^ j) g) : ℝ) / p ^ (e + j) - score a N f g / p ^ e| ≤
      ∑ v ∈ N, |(a' v : ℝ) / p ^ (e + j) - a v / p ^ e| := by
  refine normalize_comparison ?_
  rw [← score_expand_pow]
  exact score_lipschitz _ _ N _ _

end Comparison

section Weights
variable (ω : OnePoint (ZMod p) → ℝ≥0)

-- Project 11 · P.M54024 · lines 80–95
omit [Fact p.Prime] in
theorem evenWeight_even (e : ℕ) (v : OnePoint (ZMod p)) : Even (evenWeight p ω e v) := even_two_mul _

theorem evenWeight_div_le (e : ℕ) (v : OnePoint (ZMod p)) : (evenWeight p ω e v : ℝ) / p ^ e ≤ ω v := by
  have h : ((⌊(p : ℝ≥0) ^ e * ω v / 2⌋₊ : ℝ≥0) : ℝ) ≤ ((p : ℝ≥0) ^ e * ω v / 2 : ℝ≥0) :=
    NNReal.coe_le_coe.2 (Nat.floor_le zero_le)
  rw [div_le_iff₀ (scale_pos e), evenWeight]
  push_cast at h ⊢
  linarith

theorem le_evenWeight_div (e : ℕ) (v : OnePoint (ZMod p)) : (ω v : ℝ) - 2 / p ^ e ≤ (evenWeight p ω e v : ℝ) / p ^ e := by
  have h : (((p : ℝ≥0) ^ e * ω v / 2 : ℝ≥0) : ℝ) < ((⌊(p : ℝ≥0) ^ e * ω v / 2⌋₊ + 1 : ℝ≥0) : ℝ) :=
    NNReal.coe_lt_coe.2 (Nat.lt_floor_add_one _)
  rw [sub_le_iff_le_add, ← add_div, le_div_iff₀ (scale_pos e), evenWeight]
  push_cast at h ⊢
  linarith

-- Project 11 · P.M54024 · lines 101–123
theorem tendsto_evenWeight (v : OnePoint (ZMod p)) : Tendsto (fun e => (evenWeight p ω e v : ℝ) / p ^ e) atTop (𝓝 (ω v)) := by
  have h : Tendsto (fun e : ℕ => (ω v : ℝ) - 2 / p ^ e) atTop (𝓝 (ω v)) := by
    simpa using tendsto_const_nhds.sub (tendsto_div_scale (p := p) 2)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le h tendsto_const_nhds (fun e => le_evenWeight_div ω e v) fun e => evenWeight_div_le ω e v

omit [Fact p.Prime] in
theorem evenWeight_mul_prime (e : ℕ) : evenWeight p (fun v => p * ω v) e = evenWeight p ω (e + 1) := by
  funext v
  simp only [evenWeight, pow_succ, mul_assoc]

theorem tendsto_offset (e : ℕ) : Tendsto (fun j => e + j) atTop atTop :=
  tendsto_atTop_mono (fun j => Nat.le_add_left j e) tendsto_id

theorem tendsto_offset_distance (c : OnePoint (ZMod p) → ℝ) (e : ℕ) :
    Tendsto (fun j => ∑ v ∈ N, |(evenWeight p ω (e + j) v : ℝ) / p ^ (e + j) - c v|) atTop
      (𝓝 (∑ v ∈ N, |(ω v : ℝ) - c v|)) := by
  refine tendsto_finsetSum _ fun v _ => Tendsto.abs (Tendsto.sub_const ?_ _)
  exact (tendsto_evenWeight ω v).comp (tendsto_offset e)

theorem tendsto_weight_distance (ω' : OnePoint (ZMod p) → ℝ≥0) :
    Tendsto (fun e => ∑ v ∈ N, |(evenWeight p ω e v : ℝ) / p ^ e - (evenWeight p ω' e v : ℝ) / p ^ e|) atTop
      (𝓝 (∑ v ∈ N, |(ω v : ℝ) - ω' v|)) :=
  tendsto_finsetSum _ fun v _ => ((tendsto_evenWeight ω v).sub (tendsto_evenWeight ω' v)).abs

end Weights

section Limit
variable (ω : OnePoint (ZMod p) → ℝ≥0)

-- Project 11 · P.M54024 · lines 129–148
/-- Each normalized weight lies in an interval of width 2/p^e ending
at the prescribed weight. Summing over the nodes bounds all later errors. -/
theorem exists_score_limit (N : Finset (OnePoint (ZMod p))) :
    ∃ δ : ℝ≥0, Tendsto (fun e => (maxScore (evenWeight p ω e) N : ℝ) / p ^ e) atTop (𝓝 δ) := by
  have hc : CauchySeq fun e => (maxScore (evenWeight p ω e) N : ℝ) / p ^ e := by
    refine cauchySeq_of_le_tendsto_0' (fun e => (N.card * 2 : ℝ) / p ^ e) (fun e m hm => ?_) (tendsto_div_scale _)
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hm
    rw [dist_comm, Real.dist_eq]
    refine (compare_maxScore (evenWeight_even ω e) (evenWeight_even ω (e + j)) e j).trans ?_
    rw [mul_div_assoc, ← nsmul_eq_mul]
    refine Finset.sum_le_card_nsmul _ _ _ fun v _ => abs_le.2 ?_
    have h2 : (2 : ℝ) / p ^ (e + j) ≤ 2 / p ^ e :=
      div_le_div_of_nonneg_left zero_le_two (scale_pos e)
        (pow_le_pow_right₀ (Nat.one_le_cast.2 (Fact.out : p.Prime).one_le) hm)
    constructor <;> linarith [evenWeight_div_le ω e v, le_evenWeight_div ω e v, evenWeight_div_le ω (e + j) v, le_evenWeight_div ω (e + j) v]
  obtain ⟨δ, hδ⟩ := cauchySeq_tendsto_of_complete hc
  have h0 : 0 ≤ δ := by
    refine ge_of_tendsto' hδ fun e => div_nonneg ?_ (scale_pos e).le
    obtain ⟨f, g, h, h0⟩ := exists_nonnegative_maximizer _ (evenWeight_even ω e) N
    rw [maxScore_eq h]
    exact_mod_cast h0
  exact ⟨⟨δ, h0⟩, hδ⟩

-- Project 11 · P.M54024 · lines 150–162
/-- A single pair whose score beats the rounding loss determines all
sufficiently late maximizers as maps. -/
theorem stable_of_margin (h : IsCoprime f g) {e : ℕ}
    (hlt : ∑ v ∈ N, |(ω v : ℝ) - a v / p ^ e| < score a N f g / p ^ e) {F G : ℕ → (ZMod p)[X]}
    (hFG : ∀ m, Maximizes (evenWeight p ω m) N (F m) (G m)) : ∀ᶠ m in atTop, projectiveMap (F m) (G m) = projectiveMap f g := by
  obtain ⟨j₀, eventually_close⟩ := eventually_atTop.1 ((tendsto_offset_distance ω _ e).eventually_lt_const hlt)
  refine eventually_atTop.2 ⟨e + j₀, fun m hm => ?_⟩
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (le_self_add.trans hm)
  have h1 := eventually_close j (by omega)
  have h2 := (abs_le.1 (compare_expanded (N := N) a (evenWeight p ω (e + j)) f g e j)).1
  have h3 : (0 : ℝ) < (score (evenWeight p ω (e + j)) N (expand _ (p ^ j) f) (expand _ (p ^ j) g) : ℝ) / p ^ (e + j) := by
    linarith
  rw [← projectiveMap_expand_pow f g j]
  refine map_eq_of_positive (evenWeight_even ω _) (hFG _) (h.map (expand (ZMod p) (p ^ j)).toRingHom) ?_
  exact_mod_cast (div_pos_iff_of_pos_right (scale_pos _)).1 h3

-- Project 11 · P.M54024 · lines 164–177
theorem exists_stable_map {δ : ℝ} (hδ : Tendsto (fun e => (maxScore (evenWeight p ω e) N : ℝ) / p ^ e) atTop (𝓝 δ))
    (h0 : 0 < δ) : ∃ φ, ∀ F G : ℕ → (ZMod p)[X], (∀ m, Maximizes (evenWeight p ω m) N (F m) (G m)) →
      ∀ᶠ m in atTop, projectiveMap (F m) (G m) = φ := by
  have hz : Tendsto (fun e => ∑ v ∈ N, |(ω v : ℝ) - evenWeight p ω e v / p ^ e|) atTop (𝓝 0) := by
    simpa [abs_sub_comm] using tendsto_offset_distance (N := N) ω (fun v => ω v) 0
  obtain ⟨e, he⟩ := (hz.eventually_lt hδ h0).exists
  obtain ⟨f, g, h, -⟩ := exists_nonnegative_maximizer _ (evenWeight_even ω e) N
  rw [maxScore_eq h] at he
  exact ⟨projectiveMap f g, fun F G hFG => stable_of_margin ω h.1 he hFG⟩

theorem exists_maximizing_sequence (N : Finset (OnePoint (ZMod p))) :
    ∃ F G : ℕ → (ZMod p)[X], ∀ m, Maximizes (evenWeight p ω m) N (F m) (G m) := by
  choose F G h _ using fun m => exists_nonnegative_maximizer _ (evenWeight_even ω m) N
  exact ⟨F, G, h⟩

end Limit

end RationalAbcReading.Preliminary.Exchange.ProjectiveScore
