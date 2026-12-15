import RationalAbc.NodeResponse
import RationalAbc.ProfileContinuity

/-!
# From the indicator calculation to the full active split

For a slice χ(μ) = μ 1_I(μ), the remaining interpolation input
is the formula of P.M47207 lines 179–197, with the other data
coming from a profile supported outside I. We only need this
formula at active ratios. There the common coefficient is one.
The extra part belongs to the evaluation direction or has zero
weight. Orthogonality lets us combine the two output axes separately.

The approximation step then gives the split for all active profiles
without assuming an interpolation formula for arbitrary profiles.

Reading edition of Alpöge–Anonymous–Claude, project 11.
-/

open Filter Function MeasureTheory Topology
open scoped NNReal
open RationalAbcReading.Lifts RationalAbcReading.Lifts.MetricCone
noncomputable section

namespace RationalAbcReading.Preliminary.Exchange

variable {p k : ℕ} {Z : Type} [MetricSpace Z] [MetricCone Z] [HadamardSpace Z]
  {S : Type} {ω : ℝ≥0} {I : Set ℝ} {β : ℝ → ℝ≥0}

private theorem add_axes (D E : ProfileDirection p Z)
    (orth : ∀ {a b}, ValidProfile p a → ValidProfile p b → coneInner (D.point a) (E.point b) = 0)
    {a b c d : ℝ → ℝ≥0} (ha : ValidProfile p a) (hb : ValidProfile p b)
    (hc : ValidProfile p c) (hd : ValidProfile p d) :
    (D.point a ⊞₂ E.point b) ⊞₂ (D.point c ⊞₂ E.point d) =
      D.point (a + c) ⊞₂ E.point (b + d) := by
  rw [D.point_add ha hc, E.point_add hb hd]
  exact D.range_cone.product_box E.range_cone
    (by rintro _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩; exact orth hu hv)
    ⟨a, ha, rfl⟩ ⟨c, hc, rfl⟩ ⟨b, hb, rfl⟩ ⟨d, hd, rfl⟩

-- Project 11 · P.M98009 · lines 63–77
private theorem profile_step (R : ScalarResponse k S) (lo : 2 ≤ k * (ω : ℝ)) (hi : ω ≤ 1)
    (hz : ∀ μ ∈ I, β μ = 0) :
    let χ := I.indicator Real.toNNReal
    onProfile k (ω • χ + β) = (1 + R.gain ω) • χ + onProfile k β ∧
    offProfile (ω • χ + β) = χ + offProfile β := by
  have pos : ω ≠ 0 := by intro h; norm_num [h] at lo
  have eq : 1 + R.gain ω + 1 = k * ω := NNReal.coe_injective (by
    rw [NNReal.coe_add, NNReal.coe_add, (R.active ω lo hi).1]
    push_cast
    ring)
  constructor
  · funext μ
    by_cases hμ : μ ∈ I
    · simp only [onProfile, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hz μ hμ,
        mul_zero, add_zero, zero_tsub, Set.indicator_of_mem hμ]
      symm
      apply eq_tsub_of_add_eq
      rw [← mul_assoc, ← eq, add_mul (1 + R.gain ω) 1, one_mul]
    · simp [onProfile, hμ]
  · funext μ
    by_cases hμ : μ ∈ I
    · by_cases h : μ ≤ 0 <;> simp [offProfile, Set.indicator, hz μ hμ, hμ, h, pos, Real.toNNReal_of_nonpos]
    · simp [offProfile, Set.indicator, hμ]

-- Project 11 · P.M68397 · lines 159–175
private theorem split_indicator (R : ScalarResponse k S) (D : S → ProfileDirection p Z) (s t : S)
    (orth : ∀ {a b}, ValidProfile p a → ValidProfile p b →
      coneInner ((D s).point a) ((D t).point b) = 0)
    (lo : 2 ≤ k * (ω : ℝ)) (hi : ω ≤ 1)
    {χ : ℝ → ℝ≥0} (hχ : ValidProfile p χ) :
    R.common ω • ((D s).point χ ⊞₂ (D t).point χ) ⊞₂ R.gain ω • (D (R.direction ω s)).point χ =
      (D s).point ((1 + R.gain ω) • χ) ⊞₂ (D t).point χ := by
  have act := R.active ω lo hi
  have common : R.common ω = 1 := NNReal.coe_injective (by rw [R.common_coe, act.1]; simp)
  have extra : R.gain ω • (D (R.direction ω s)).point χ = R.gain ω • (D s).point χ := by
    rcases eq_zero_or_pos (R.gain ω) with h | h
    · rw [h, MetricCone.zero_smul', MetricCone.zero_smul']
    · rw [act.2 h, id_eq]
  have h := add_axes (D s) (D t) orth hχ hχ (hχ.smul (R.gain ω))
    (show ValidProfile p 0 from ValidProfile.const 0)
  rw [(D t).point_zero, box_zero, add_zero, (D s).point_smul hχ] at h
  rw [common, one_smul, extra, add_smul, one_smul]
  exact h

namespace ProjectiveInterpolation

variable [Fact p.Prime] {K Y : Type} [MetricSpace Y] [MetricCone Y]
  (J : ProjectiveInterpolation K Z Y) (e : OnePoint (ZMod p) ↪ OnePoint K)
  (N : Finset (OnePoint (ZMod p))) (D : OnePoint (ZMod p) → ProfileDirection p Z)
  (s t : OnePoint (ZMod p))

-- Project 11 · P.M13756 · lines 23–25
def profileValue (γ : ℝ → ℝ≥0) : Z :=
  J.interpolate (N.map e) (fun v => (D (invFun e v)).point γ) (e s)

-- Project 11 · P.M47207 · lines 93–95, 179–197
/-- One indicator with an arbitrary disjoint profile in the background.
The common vector is expressed using the chosen orthogonal axes. -/
def IndicatorLaw : Prop :=
  ∀ {I : Set ℝ}, MeasurableSet I → ∀ ω : ℝ≥0, 2 ≤ N.card * (ω : ℝ) → ω ≤ 1 →
    ∀ {β}, ValidProfile p β → (∀ μ ∈ I, β μ = 0) →
      let χ := I.indicator Real.toNNReal
      let R := ProjectiveScore.response N
      J.interpolate (N.map e)
        (fun v => ω • (D (invFun e v)).point χ ⊞₂ (D (invFun e v)).point β) (e s) =
        (R.common ω • ((D s).point χ ⊞₂ (D t).point χ) ⊞₂ R.gain ω • (D (R.direction ω s)).point χ) ⊞₂
          J.profileValue e N D s β

-- Project 11 · P.M98009 · lines 115–145
-- Project 11 · P.M68397 · lines 159–175
theorem split_of_indicators
    (orth : ∀ {a b}, ValidProfile p a → ValidProfile p b →
      coneInner ((D s).point a) ((D t).point b) = 0)
    (atom : J.IndicatorLaw e N D s t)
    {γ : ℝ → ℝ≥0} (hγ : ValidProfile p γ)
    (active : ∀ μ ∈ Set.Ico 1 (p : ℝ), γ μ = 0 ∨ 2 * μ ≤ N.card * (γ μ : ℝ) ∧ (γ μ : ℝ) ≤ μ) :
    J.profileValue e N D s γ = (D s).point (onProfile N.card γ) ⊞₂ (D t).point (offProfile γ) := by
  refine split_by_approximation (J.profileValue e N D s) (D s) (D t) ?_ ?_ ?_ hγ active
  · intro a b h
    exact J.tendsto_interpolate (N.map e) (e s) fun v _ => h (D (invFun e v))
  · apply dist_eq_zero.mp
    change coneNorm (J.profileValue e N D s 0) = 0
    refine le_antisymm ?_ (coneNorm_nonneg _)
    exact (J.norm_le (N.map e) (fun v => (D (invFun e v)).point 0) (e s)).trans
      (by simp [ProfileDirection.point_zero, coneNorm_zero])
  · intro I hm ω lo hi β hb hz ih
    let R := ProjectiveScore.response N
    let χ := I.indicator Real.toNNReal
    have hχ : ValidProfile p χ := ValidProfile.toNNReal.indicator hm
    have split := profile_step R lo hi hz
    have add : J.profileValue e N D s (ω • χ + β) =
        (R.common ω • ((D s).point χ ⊞₂ (D t).point χ) ⊞₂ R.gain ω • (D (R.direction ω s)).point χ) ⊞₂
          J.profileValue e N D s β := by
      unfold profileValue
      simp only [ProfileDirection.point_add _ (hχ.smul ω) hb, ProfileDirection.point_smul _ hχ]
      exact atom hm ω lo hi hb hz
    dsimp only
    rw [add, ih, split_indicator R D s t orth lo hi hχ, split.1, split.2]
    exact add_axes (D s) (D t) orth (hχ.smul _) hχ (hb.on_profile _) hb.off_profile

end ProjectiveInterpolation

end RationalAbcReading.Preliminary.Exchange
