import RationalAbc.ProfileField
import Mathlib.MeasureTheory.Function.Floor

/-!
# Approximating an active profile by finitely many ratios

If a frequency is active, γ(μ)/μ is in [2/k,1]. Round that ratio
up to a multiple of δ and cap the result at one. The new ratio
stays active. A zero input stays zero. This choice lets us work
entirely inside the two-direction case of the response.

Reading edition of Alpöge–Anonymous–Claude, project 11, P.M98009
lines 78–124. The archive rounds down and uses the full response.
-/

open Filter MeasureTheory Topology
open scoped NNReal
open RationalAbcReading.Lifts RationalAbcReading.Lifts.MetricCone

noncomputable section

namespace RationalAbcReading.Preliminary.Exchange

variable {p k : ℕ} {γ : ℝ → ℝ≥0}

-- Project 11 · P.M98009 · lines 78–95
/-- Each new value of the tag contributes an indicator disjoint from
the union of the preceding slices. -/
private theorem tagged_steps (H : (ℝ → ℝ≥0) → Prop) (base : H 0)
    (step : ∀ {I : Set ℝ}, MeasurableSet I → ∀ ω : ℝ≥0, 2 ≤ k * (ω : ℝ) → ω ≤ 1 →
      ∀ {β}, ValidProfile p β → (∀ μ ∈ I, β μ = 0) → H β →
        H (ω • I.indicator Real.toNNReal + β))
    {κ : ℝ → ℕ} (hκ : Measurable κ) (c : ℕ → ℝ≥0)
    (hc : ∀ i, c i = 0 ∨ 2 ≤ k * (c i : ℝ) ∧ c i ≤ 1) (n : ℕ) :
    ValidProfile p (fun μ => if κ μ < n then c (κ μ) * μ.toNNReal else 0) ∧
      H (fun μ => if κ μ < n then c (κ μ) * μ.toNNReal else 0) := by
  induction n with
  | zero => simp only [Nat.not_lt_zero, ↓reduceIte]; exact ⟨ValidProfile.const 0, base⟩
  | succ n ih =>
    have hm := hκ (measurableSet_singleton n)
    have split : (fun μ => if κ μ < n + 1 then c (κ μ) * μ.toNNReal else 0) =
        c n • (κ ⁻¹' {n}).indicator Real.toNNReal + fun μ => if κ μ < n then c (κ μ) * μ.toNNReal else 0 := by
      funext μ
      rcases lt_trichotomy (κ μ) n with h | h | h
      · simp [h, h.ne, h.le]
      · simp [h]
      · simp [h.ne', h.not_gt, h.not_ge]
    rw [split]
    refine ⟨((ValidProfile.toNNReal.indicator hm).smul _).add ih.1, ?_⟩
    rcases hc n with hn | hn
    · simpa [hn] using ih.2
    exact step hm _ hn.1 hn.2 ih.1 (fun μ hμ => by
      change κ μ = n at hμ
      simp [hμ]) ih.2

-- Project 11 · P.M98009 · lines 97–124
theorem exists_active_approximation (H : (ℝ → ℝ≥0) → Prop) (base : H 0)
    (step : ∀ {I : Set ℝ}, MeasurableSet I → ∀ ω : ℝ≥0, 2 ≤ k * (ω : ℝ) → ω ≤ 1 →
      ∀ {β}, ValidProfile p β → (∀ μ ∈ I, β μ = 0) → H β →
        H (ω • I.indicator Real.toNNReal + β))
    (hγ : ValidProfile p γ)
    (active : ∀ μ ∈ Set.Ico 1 (p : ℝ), γ μ = 0 ∨ 2 * μ ≤ k * (γ μ : ℝ) ∧ (γ μ : ℝ) ≤ μ)
    (δ : ℝ≥0) (hδ : 0 < δ) :
    ∃ β, ValidProfile p β ∧ H β ∧ ∀ μ ∈ Set.Ico 1 (p : ℝ),
      (γ μ = 0 ∧ β μ = 0) ∨ (2 * μ ≤ k * (γ μ : ℝ) ∧
        (γ μ : ℝ) ≤ β μ ∧ (β μ : ℝ) ≤ γ μ + δ * p) := by
  let κ := fun μ : ℝ => ⌈(γ μ : ℝ) / (δ * μ)⌉₊
  let z := fun i : ℕ => min 1 ((i : ℝ≥0) * δ)
  let c := fun i => if 2 ≤ k * (z i : ℝ) then z i else 0
  have hκ : Measurable κ := (hγ.1.coe_nnreal_real.div (measurable_id.const_mul _)).nat_ceil
  have hc : ∀ i, c i = 0 ∨ 2 ≤ k * (c i : ℝ) ∧ c i ≤ 1 := by
    intro i
    unfold c
    split_ifs with h
    · exact Or.inr ⟨h, min_le_left _ _⟩
    · exact Or.inl rfl
  obtain ⟨valid, good⟩ := tagged_steps H base step hκ c hc (⌈1 / (δ : ℝ)⌉₊ + 1)
  refine ⟨_, valid, good, fun μ hμ => ?_⟩
  have hμ₀ := zero_lt_one.trans_le hμ.1
  have hδ' : 0 < (δ : ℝ) := hδ
  have pos := mul_pos hδ' hμ₀
  rcases active μ hμ with hz | ⟨lo, hi⟩
  · exact Or.inl ⟨hz, by simp [κ, c, z, hz]⟩
  have index : κ μ < ⌈1 / (δ : ℝ)⌉₊ + 1 := by
    refine Nat.lt_succ_of_le (Nat.ceil_mono ?_)
    rw [div_le_div_iff₀ pos hδ', one_mul, mul_comm (γ μ : ℝ)]
    exact mul_le_mul_of_nonneg_left hi hδ'.le
  have lower : (γ μ : ℝ) ≤ (κ μ : ℝ) * (δ * μ) :=
    (div_le_iff₀ pos).1 (Nat.le_ceil _)
  have upper : (κ μ : ℝ) * (δ * μ) < (γ μ : ℝ) + δ * μ := by
    have h := (lt_div_iff₀ pos).1 (show (κ μ : ℝ) - 1 < (γ μ : ℝ) / (δ * μ) by
      linarith [show (κ μ : ℝ) < (γ μ : ℝ) / (δ * μ) + 1 from Nat.ceil_lt_add_one (by positivity)])
    linarith
  have le : (γ μ : ℝ) ≤ (z (κ μ) : ℝ) * μ := by
    dsimp only [z]
    push_cast
    rw [min_mul_of_nonneg _ _ hμ₀.le, one_mul, mul_assoc]
    exact le_min hi lower
  have eligible : 2 ≤ k * (z (κ μ) : ℝ) := by
    rw [← mul_le_mul_iff_left₀ hμ₀, mul_assoc]
    exact lo.trans (mul_le_mul_of_nonneg_left le (by positivity))
  right
  simp only [index, ↓reduceIte, c, eligible, NNReal.coe_mul, Real.coe_toNNReal _ hμ₀.le]
  refine ⟨lo, le, ?_⟩
  have le' : (z (κ μ) : ℝ) ≤ (κ μ : ℝ) * δ := by
    dsimp only [z]
    push_cast
    exact min_le_right _ _
  exact (mul_le_mul_of_nonneg_right le' hμ₀.le).trans (by
    rw [mul_assoc]
    linarith [mul_le_mul_of_nonneg_left hμ.2.le hδ'.le])

end RationalAbcReading.Preliminary.Exchange
