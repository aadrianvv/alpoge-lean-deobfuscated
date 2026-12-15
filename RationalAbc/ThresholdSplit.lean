import RationalAbc.ActiveTests

/-!
# From the critical weight to every active profile

Assume the four-point bound on probes, the two-node formula and
a common frame on each measurable slice. On that frame assume the
three-node normalization and vanishing of the centered interpolant
at the critical weight 2/k, with zero background. The active split
then follows at all higher weights up to one and for their mixtures.

The archive proves a broader statement for arbitrary weights and
backgrounds. This alternative proof uses the critical case only.

Reading edition of Alpöge–Anonymous–Claude, project 11.
-/

open Function MeasureTheory RationalAbcReading.Lifts RationalAbcReading.Lifts.MetricCone
open scoped NNReal
noncomputable section

namespace RationalAbcReading.Preliminary.Exchange.ProjectiveInterpolation

variable {p : ℕ} [Fact p.Prime] {K Z Y : Type} [MetricSpace Z] [MetricCone Z] [HadamardSpace Z]
  [MetricSpace Y] [MetricCone Y] (J : ProjectiveInterpolation K Z Y)
  (e : OnePoint (ZMod p) ↪ OnePoint K) (N : Finset (OnePoint (ZMod p)))
  (D : OnePoint (ZMod p) → ProfileDirection p Z) (s t : OnePoint (ZMod p))

omit [Fact p.Prime] in
private theorem profiles {g γ : ℝ → ℝ≥0}
    (eq : (N.card : ℝ≥0) • γ = (2 : ℝ≥0) • offProfile γ + g) :
    onProfile N.card γ = offProfile γ + g := by
  funext μ
  have coeff : (N.card : ℝ≥0) * γ μ = 2 * offProfile γ μ + g μ := congrFun eq μ
  by_cases h : γ μ = 0
  · have hz : g μ = 0 := by simpa [h, offProfile] using coeff.symm
    simp [onProfile, offProfile, h, hz]
  · apply Eq.trans (show onProfile N.card γ μ = N.card * γ μ - μ.toNNReal from rfl)
    symm
    apply eq_tsub_of_add_eq
    rw [coeff, Pi.add_apply, offProfile, Set.indicator_of_mem (show μ ∈ {μ | γ μ ≠ 0} from h)]
    ring

-- Project 11 · P.M68397 · lines 159–175
theorem split_of_threshold (hst : s ≠ t) (orth : OrthogonalDirections D)
    (four : J.FourPointProbe) (pair : J.PairFormula)
    (frames : ∀ I : Set ℝ, MeasurableSet I →
      ∃ F : IndicatorFrame D (I.indicator Real.toNNReal),
        J.ThreeNodeFixed e F.centered ∧ (3 ≤ N.card → J.ZeroAtThreshold e N s F))
    {γ : ℝ → ℝ≥0} (hγ : ValidProfile p γ)
    (active : ∀ μ ∈ Set.Ico 1 (p : ℝ), γ μ = 0 ∨ 2 * μ ≤ N.card * (γ μ : ℝ) ∧ (γ μ : ℝ) ≤ μ) :
    J.profileValue e N D s γ = (D s).point (onProfile N.card γ) ⊞₂ (D t).point (offProfile γ) := by
  by_cases hk : 2 ≤ N.card
  case neg =>
    have vanish (μ) (hμ : μ ∈ Set.Ico 1 (p : ℝ)) : γ μ = 0 := by
      rcases active μ hμ with h | ⟨lo, hi⟩
      · exact h
      have card : (N.card : ℝ) ≤ 1 := by exact_mod_cast (show N.card ≤ 1 by omega)
      linarith [hμ.1, mul_le_mul_of_nonneg_right card (γ μ).coe_nonneg]
    have atZero (v) : (D v).point γ = 0 :=
      ((D v).point_congr hγ (ValidProfile.const 0) vanish).trans (D v).point_zero
    have off : (D t).point (offProfile γ) = (D t).point 0 :=
      (D t).point_congr hγ.off_profile (ValidProfile.const 0) fun μ hμ =>
        (profile_zero (k := N.card) (vanish μ hμ)).2
    have main_zero : (D s).point (onProfile N.card γ) = (D s).point 0 :=
      (D s).point_congr (hγ.on_profile _) (ValidProfile.const 0) fun μ hμ =>
        (profile_zero (k := N.card) (vanish μ hμ)).1
    rw [off, main_zero, ProfileDirection.point_zero, ProfileDirection.point_zero, box_zero]
    apply dist_eq_zero.mp
    change coneNorm (J.profileValue e N D s γ) = 0
    refine le_antisymm ?_ (coneNorm_nonneg _)
    exact (J.norm_le (N.map e) (fun v => (D (invFun e v)).point γ) (e s)).trans
      (by simp [atZero, coneNorm_zero])
  refine split_by_steps (J.profileValue e N D s) (D s) (D t) ?_ (J.ActiveTest e N D s)
    (J.test_zero e N D s) ?_ ?_ hγ active
  · intro a b h
    exact J.tendsto_interpolate (N.map e) (e s) fun v _ => h (D (invFun e v))
  · intro I hm ω lo hi β hb hz ih
    obtain ⟨F, fixed, _⟩ := frames I hm
    have hχ : ValidProfile p (I.indicator Real.toNNReal) := ValidProfile.toNNReal.indicator hm
    refine J.test_add e N D s (hχ.smul ω) hb ?_
      (J.test_indicator e N D s pair orth hm F fixed lo hi) ih
    intro μ
    by_cases h : μ ∈ I
    · rw [hz μ h, zero_mul]
    · simp [h]
  · rintro b hb ⟨g, hg, eq, test⟩
    obtain ⟨F, _, zero⟩ := frames {μ | b μ ≠ 0} (hb.1 (measurableSet_singleton 0).compl)
    have lower := test 0 (ValidProfile.const 0) fun μ => zero_mul _
    rw [add_zero] at lower
    rw [profiles N eq]
    refine J.identify_profile e N s t F four (by omega) hst orth hb.off_profile ?_ hb hg eq lower
    by_cases h3 : 3 ≤ N.card
    · exact zero h3
    unfold ZeroAtThreshold
    refine pair _ (by rw [Finset.card_map]; omega) _ ?_ _
    intro v hv w hw ne
    obtain ⟨v, _, rfl⟩ := Finset.mem_map.1 hv
    obtain ⟨w, _, rfl⟩ := Finset.mem_map.1 hw
    rw [leftInverse_invFun e.injective, leftInverse_invFun e.injective]
    exact opposite_smul (F.centered_opposite hb.off_profile fun h => ne (congrArg e h)) _

end RationalAbcReading.Preliminary.Exchange.ProjectiveInterpolation
