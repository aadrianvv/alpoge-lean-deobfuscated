import RationalAbc.SliceProbe
import RationalAbc.CriticalProfile

/-!
# Adding the lower tests on disjoint slices

Write kγ = 2χ + g, with χ the identity function on the support
of γ and zero elsewhere. Test against the point in direction s
with profile g. In the induction retain an arbitrary extra profile
away from the current support. Then each of two disjoint pieces
can play the role of background while the other is tested.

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
  {γ β a b : ℝ → ℝ≥0}

-- Project 11 · P.M98009 · lines 63–95
-- We strengthen the induction by keeping an arbitrary disjoint background.
def ActiveTest (γ : ℝ → ℝ≥0) : Prop :=
  ∃ g : ℝ → ℝ≥0, ValidProfile p g ∧ (N.card : ℝ≥0) • γ = (2 : ℝ≥0) • offProfile γ + g ∧
    ∀ δ : ℝ → ℝ≥0, ValidProfile p δ → (∀ μ, δ μ * γ μ = 0) →
      coneInner ((D s).point (offProfile γ + g)) ((D s).point g) ≤
        coneInner (J.profileValue e N D s (γ + δ)) ((D s).point g)

omit [Fact p.Prime] in
theorem test_zero : J.ActiveTest e N D s 0 := by
  refine ⟨0, ValidProfile.const 0, ?_, ?_⟩
  · funext μ
    simp [offProfile]
  · simp [ProfileDirection.point_zero, coneInner_zero_right]

private theorem off_add (hz : ∀ μ, β μ * γ μ = 0) :
    offProfile (γ + β) = offProfile γ + offProfile β := by
  funext μ
  rcases mul_eq_zero.mp (hz μ) with h | h <;> simp [offProfile, Set.indicator, h]

omit [Fact p.Prime] [HadamardSpace Z] in
private theorem pairing_add (E : ProfileDirection p Z) (ha : ValidProfile p a) (hb : ValidProfile p b)
    (hc : ValidProfile p γ) :
    coneInner (E.point (a + b)) (E.point γ) =
      coneInner (E.point a) (E.point γ) + coneInner (E.point b) (E.point γ) := by
  rw [E.pairing (ha.add hb) hc, E.pairing ha hc, E.pairing hb hc,
    ← integral_add (ha.integrable_product hc) (hb.integrable_product hc)]
  exact integral_congr_ae (.of_forall fun μ => by simp [add_mul])

omit [Fact p.Prime] [HadamardSpace Z] in
private theorem cross_zero (E : ProfileDirection p Z) (hγ : ValidProfile p γ)
    (ha : ValidProfile p a) (hb : ValidProfile p b)
    (wa : (N.card : ℝ≥0) • γ = (2 : ℝ≥0) • offProfile γ + a)
    (wb : (N.card : ℝ≥0) • β = (2 : ℝ≥0) • offProfile β + b)
    (hz : ∀ μ, β μ * γ μ = 0) : coneInner (E.point (offProfile γ + a)) (E.point b) = 0 := by
  rw [E.pairing (hγ.off_profile.add ha) hb]
  have aux {u g : ℝ → ℝ≥0} (eq : (N.card : ℝ≥0) • u = (2 : ℝ≥0) • offProfile u + g)
      {μ} (h : u μ = 0) : g μ = 0 := by
    simpa [h, offProfile] using (congrFun eq μ).symm
  have z (μ) : ((offProfile γ + a) μ : ℝ) * b μ = 0 := by
    rcases mul_eq_zero.mp (hz μ) with h | h
    · rw [aux wb h, NNReal.coe_zero, mul_zero]
    · simp [aux wa h, offProfile, h]
  simp only [z, integral_zero]

omit [Fact p.Prime] in
theorem test_add (hγ : ValidProfile p γ) (hb : ValidProfile p β) (hz : ∀ μ, β μ * γ μ = 0)
    (tγ : J.ActiveTest e N D s γ) (tb : J.ActiveTest e N D s β) : J.ActiveTest e N D s (γ + β) := by
  obtain ⟨a, ha, wa, ta⟩ := tγ
  obtain ⟨b, hb', wb, tb'⟩ := tb
  refine ⟨a + b, ha.add hb', ?_, ?_⟩
  · rw [smul_add, wa, wb, off_add hz, smul_add, add_add_add_comm]
  intro δ hd h
  have dis (μ) : δ μ * γ μ = 0 ∧ δ μ * β μ = 0 := by
    apply (add_eq_zero_iff_of_nonneg zero_le zero_le).mp
    simpa only [Pi.add_apply, mul_add] using h μ
  have left := ta (β + δ) (hb.add hd) fun μ => by simp [add_mul, hz μ, (dis μ).1]
  have right := tb' (γ + δ) (hγ.add hd) fun μ => by simp [add_mul, mul_comm (γ μ), hz μ, (dis μ).2]
  rw [← add_assoc] at left
  rw [← add_assoc, add_comm β γ] at right
  have rev (μ) : γ μ * β μ = 0 := (mul_comm _ _).trans (hz μ)
  have p1 := hγ.off_profile.add ha
  have p2 := hb.off_profile.add hb'
  rw [off_add hz, add_add_add_comm, pairing_add _ p1 p2 (ha.add hb'),
    coneInner_comm _ ((D s).point (a + b)), pairing_add _ ha hb' p1,
    coneInner_comm _ ((D s).point (a + b)), pairing_add _ ha hb' p2,
    coneInner_comm ((D s).point a), coneInner_comm ((D s).point b),
    coneInner_comm ((D s).point a), coneInner_comm ((D s).point b),
    cross_zero N _ hγ ha hb' wa wb hz, cross_zero N _ hb hb' ha wb wa rev,
    add_zero, zero_add, ProfileDirection.point_add _ ha hb']
  exact (add_le_add left right).trans (coneInner_add_le_box _ _ _)

theorem test_indicator (pair : J.PairFormula) (orth : OrthogonalDirections D)
    {I : Set ℝ} (hm : MeasurableSet I)
    (F : IndicatorFrame D (I.indicator Real.toNNReal)) (fixed : J.ThreeNodeFixed e F.centered)
    {ω : ℝ≥0} (lo : 2 ≤ N.card * (ω : ℝ)) (hi : ω ≤ 1) :
    J.ActiveTest e N D s (ω • I.indicator Real.toNNReal) := by
  let χ := I.indicator Real.toNNReal
  let a := (N.card : ℝ≥0) * ω - 2
  have pos : ω ≠ 0 := by intro h; norm_num [h] at lo
  have le : (2 : ℝ≥0) ≤ N.card * ω := by exact_mod_cast lo
  have off : offProfile (ω • χ) = χ := by
    funext μ
    by_cases h : μ ∈ I
    · by_cases hx : μ ≤ 0 <;> simp [offProfile, Set.indicator, χ, h, hx, pos, Real.toNNReal_of_nonpos]
    · simp [offProfile, Set.indicator, χ, h]
  have hχ : ValidProfile p χ := ValidProfile.toNNReal.indicator hm
  change J.ActiveTest e N D s (ω • χ)
  refine ⟨a • χ, hχ.smul _, ?_, ?_⟩
  · rw [off, smul_smul, ← add_smul, show 2 + a = N.card * ω from add_tsub_cancel_of_le le]
  intro δ hd hz
  have dis (μ) : δ μ * χ μ = 0 := by
    have eq := hz μ
    rw [Pi.smul_apply, smul_eq_mul, mul_left_comm] at eq
    exact (mul_eq_zero.mp eq).resolve_left pos
  have test := J.slice_test e N s F pair orth hχ fixed hd dis hi
  have coef : 1 + (a : ℝ) = N.card * (ω : ℝ) - 1 := by
    dsimp only [a]
    rw [NNReal.coe_sub le]
    push_cast
    ring
  rw [off, show χ + a • χ = (1 + a) • χ by rw [add_smul, one_smul],
    ProfileDirection.point_smul _ hχ, ProfileDirection.point_smul _ hχ, coneInner_smul_right,
    coneInner_smul_left, coneInner_self, coneInner_smul_right, NNReal.coe_add, NNReal.coe_one, coef]
  exact mul_le_mul_of_nonneg_left test (NNReal.coe_nonneg _)

end RationalAbcReading.Preliminary.Exchange.ProjectiveInterpolation
