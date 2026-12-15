import RationalAbc.ActiveApproximation
import RationalAbc.InterpolationContinuity

/-!
# Passing the two profile coordinates to a limit

A uniform error ε on [1,p) costs at most ε times the square
root of the mass in any fixed direction. The upper approximation
of the input preserves its support and changes the on-profile
by at most k times the initial error.

Reading edition of Alpöge–Anonymous–Claude, project 11, P.M98009
lines 115–140. Here we pass to the limit after reducing to two
directions, so the off-profile is unchanged at every step.
-/

open Filter MeasureTheory Topology
open scoped NNReal
open RationalAbcReading.Lifts RationalAbcReading.Lifts.MetricCone

noncomputable section

namespace RationalAbcReading.Preliminary.Exchange

variable {p k : ℕ} {γ : ℝ → ℝ≥0} {Z : Type} [MetricSpace Z] [MetricCone Z]

theorem ProfileDirection.point_limit (D : ProfileDirection p Z) (hγ : ValidProfile p γ)
    {β : ℝ≥0 → ℝ → ℝ≥0} (a : ℝ)
    (h : ∀ᶠ δ in 𝓝[>] (0 : ℝ≥0), ValidProfile p (β δ) ∧
      ∀ μ ∈ Set.Ico 1 (p : ℝ), |(β δ μ : ℝ) - γ μ| ≤ δ * a) :
    Tendsto (fun δ => D.point (β δ)) (𝓝[>] (0 : ℝ≥0)) (𝓝 (D.point γ)) := by
  have support : ∀ᵐ μ ∂logMeasure p, μ ∈ Set.Ico 1 (p : ℝ) := by
    rw [logMeasure, ae_withDensity_iff (by fun_prop)]
    filter_upwards [ae_restrict_mem measurableSet_Ico] with μ hμ
    exact fun _ => hμ
  have one : Integrable (fun _ => (1 : ℝ)) (logMeasure p) := by
    simpa using (ValidProfile.const (p := p) 1).integrable_product (ValidProfile.const 1)
  let bound := fun δ : ℝ≥0 => Real.sqrt ((logMeasure p).real Set.univ * ((δ : ℝ) * a) ^ 2)
  have lim : Tendsto bound (𝓝[>] 0) (𝓝 0) := by
    have cont : Continuous bound := by unfold bound; fun_prop
    simpa [bound] using (cont.tendsto 0).mono_left
      (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ≥0)))
  refine tendsto_iff_dist_tendsto_zero.2 (tendsto_of_tendsto_of_tendsto_of_le_of_le'
    tendsto_const_nhds lim (.of_forall fun _ => dist_nonneg) ?_)
  filter_upwards [h] with δ hδ
  apply Real.le_sqrt_of_sq_le
  rw [D.dist_sq hδ.1 hγ]
  have c : Integrable (fun _ => ((δ : ℝ) * a) ^ 2) (logMeasure p) := by
    simpa using one.const_mul (((δ : ℝ) * a) ^ 2)
  rw [← smul_eq_mul, ← integral_const]
  refine integral_mono_of_nonneg (.of_forall fun _ => sq_nonneg _) c ?_
  filter_upwards [support] with μ hμ
  exact sq_le_sq.2 ((hδ.2 μ hμ).trans (le_abs_self _))

variable [HadamardSpace Z]

-- Project 11 · P.M98009 · lines 115–140
/-- Carry an auxiliary assertion through the finite induction. It only
has to imply the split once every slice has been included. -/
theorem split_by_steps (F : (ℝ → ℝ≥0) → Z) (D E : ProfileDirection p Z)
    (cont : ∀ {a : ℝ → ℝ≥0} {b : ℝ≥0 → ℝ → ℝ≥0},
      (∀ T : ProfileDirection p Z, Tendsto (fun δ => T.point (b δ)) (𝓝[>] (0 : ℝ≥0)) (𝓝 (T.point a))) →
      Tendsto (fun δ => F (b δ)) (𝓝[>] (0 : ℝ≥0)) (𝓝 (F a)))
    (H : (ℝ → ℝ≥0) → Prop) (zero : H 0)
    (step : ∀ {I : Set ℝ}, MeasurableSet I → ∀ ω : ℝ≥0, 2 ≤ k * (ω : ℝ) → ω ≤ 1 →
      ∀ {β}, ValidProfile p β → (∀ μ ∈ I, β μ = 0) →
        H β → H (ω • I.indicator Real.toNNReal + β))
    (finish : ∀ b, ValidProfile p b → H b → F b = D.point (onProfile k b) ⊞₂ E.point (offProfile b))
    (hγ : ValidProfile p γ)
    (active : ∀ μ ∈ Set.Ico 1 (p : ℝ), γ μ = 0 ∨ 2 * μ ≤ k * (γ μ : ℝ) ∧ (γ μ : ℝ) ≤ μ) :
    F γ = D.point (onProfile k γ) ⊞₂ E.point (offProfile γ) := by
  choose! b hb using exists_active_approximation H zero step hγ active
  have approx : ∀ᶠ δ in 𝓝[>] (0 : ℝ≥0), ValidProfile p (b δ) ∧ H (b δ) ∧
      ∀ μ ∈ Set.Ico 1 (p : ℝ), (γ μ = 0 ∧ b δ μ = 0) ∨ (2 * μ ≤ k * (γ μ : ℝ) ∧
        (γ μ : ℝ) ≤ b δ μ ∧ (b δ μ : ℝ) ≤ γ μ + δ * p) :=
    eventually_nhdsWithin_of_forall hb
  have input : Tendsto (fun δ => F (b δ)) (𝓝[>] (0 : ℝ≥0)) (𝓝 (F γ)) := by
    apply cont
    intro T
    apply T.point_limit hγ p
    filter_upwards [approx] with δ hd
    refine ⟨hd.1, fun μ hμ => ?_⟩
    rcases hd.2.2 μ hμ with ⟨hz, hz'⟩ | ⟨_, hlo, hhi⟩
    · rw [hz, hz', sub_self, abs_zero]
      positivity
    · rw [abs_of_nonneg (sub_nonneg.2 hlo)]
      linarith
  have output : Tendsto (fun δ => D.point (onProfile k (b δ))) (𝓝[>] (0 : ℝ≥0))
      (𝓝 (D.point (onProfile k γ))) := by
    apply D.point_limit (hγ.on_profile k) (k * (p : ℝ))
    filter_upwards [approx] with δ hd
    refine ⟨hd.1.on_profile k, fun μ hμ => ?_⟩
    rcases hd.2.2 μ hμ with ⟨hz, hz'⟩ | ⟨ha, hlo, hhi⟩
    · rw [(profile_zero (k := k) hz).1, (profile_zero (k := k) hz').1, sub_self, abs_zero]
      positivity
    · have h₁ := mul_le_mul_of_nonneg_left hlo (Nat.cast_nonneg k : (0 : ℝ) ≤ _)
      have h₂ := mul_le_mul_of_nonneg_left hhi (Nat.cast_nonneg k : (0 : ℝ) ≤ _)
      have pos := zero_lt_one.trans_le hμ.1
      rw [(profile_active pos ha).1, (profile_active pos (ha.trans h₁)).1, abs_le]
      constructor <;> linarith
  have target : Tendsto (fun δ => D.point (onProfile k (b δ)) ⊞₂ E.point (offProfile γ))
      (𝓝[>] (0 : ℝ≥0)) (𝓝 (D.point (onProfile k γ) ⊞₂ E.point (offProfile γ))) := by
    apply tendsto_iff_dist_tendsto_zero.2
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (tendsto_iff_dist_tendsto_zero.1 output) (fun _ => dist_nonneg) fun δ => ?_
    exact (dist_box_le (D.point (onProfile k (b δ))) (E.point (offProfile γ))
      (D.point (onProfile k γ)) (E.point (offProfile γ))).trans (by rw [dist_self, add_zero])
  refine tendsto_nhds_unique_of_eventuallyEq input target ?_
  filter_upwards [approx] with δ hd
  have eq : E.point (offProfile (b δ)) = E.point (offProfile γ) := by
    apply E.point_congr hd.1.off_profile hγ.off_profile
    intro μ hμ
    rcases hd.2.2 μ hμ with ⟨hz, hz'⟩ | ⟨ha, hlo, _⟩
    · rw [(profile_zero (k := k) hz).2, (profile_zero (k := k) hz').2]
    · have pos := zero_lt_one.trans_le hμ.1
      apply NNReal.coe_injective
      rw [(profile_active pos ha).2, (profile_active pos
        (ha.trans (mul_le_mul_of_nonneg_left hlo (by positivity)))).2]
  exact (finish _ hd.1 hd.2.1).trans (by rw [eq])

-- Project 11 · P.M98009 · lines 115–140
/-- To obtain the split for every active profile, it suffices to add
one constant-ratio indicator at a time on disjoint supports. -/
theorem split_by_approximation (F : (ℝ → ℝ≥0) → Z) (D E : ProfileDirection p Z)
    (cont : ∀ {a : ℝ → ℝ≥0} {b : ℝ≥0 → ℝ → ℝ≥0},
      (∀ T : ProfileDirection p Z, Tendsto (fun δ => T.point (b δ)) (𝓝[>] (0 : ℝ≥0)) (𝓝 (T.point a))) →
      Tendsto (fun δ => F (b δ)) (𝓝[>] (0 : ℝ≥0)) (𝓝 (F a)))
    (base : F 0 = 0)
    (step : ∀ {I : Set ℝ}, MeasurableSet I → ∀ ω : ℝ≥0, 2 ≤ k * (ω : ℝ) → ω ≤ 1 →
      ∀ {β}, ValidProfile p β → (∀ μ ∈ I, β μ = 0) →
        F β = D.point (onProfile k β) ⊞₂ E.point (offProfile β) →
        let b := ω • I.indicator Real.toNNReal + β
        F b = D.point (onProfile k b) ⊞₂ E.point (offProfile b))
    (hγ : ValidProfile p γ)
    (active : ∀ μ ∈ Set.Ico 1 (p : ℝ), γ μ = 0 ∨ 2 * μ ≤ k * (γ μ : ℝ) ∧ (γ μ : ℝ) ≤ μ) :
    F γ = D.point (onProfile k γ) ⊞₂ E.point (offProfile γ) := by
  let H := fun b => F b = D.point (onProfile k b) ⊞₂ E.point (offProfile b)
  have zero : H 0 := by
    have hon : onProfile k 0 = 0 := by funext μ; simp [onProfile]
    have hoff : offProfile 0 = 0 := by funext μ; simp [offProfile]
    simp [H, base, hon, hoff, D.point_zero, E.point_zero]
  exact split_by_steps F D E cont H zero step (fun _ _ hb => hb) hγ active

end RationalAbcReading.Preliminary.Exchange
