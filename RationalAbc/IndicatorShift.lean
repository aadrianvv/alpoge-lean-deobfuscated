import RationalAbc.IndicatorFrame
import RationalAbc.IndicatorInterpolation

/-!
# Returning the common part of an indicator

At each node, replace the weighted point by its centered version and a
translation of size ω/2. Interpolation sums these translations. Of the
resulting total, half the gain goes back into the selected point and
the rest becomes the common term.

This step still needs the centered interpolation theorem for the
underlying geometry and the three-point normalization of each centered
indicator. Its background points pair to zero with every centered
point, which implies all three cancellation tests in the archive.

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

-- Project 11 · P.M90152 · lines 16–19
-- Project 11 · P.M47207 · lines 152–164
open Classical in
/-- Interpolate at zero, one and infinity, then evaluate at every
prime-field direction. The values must recover the original family. -/
def ThreeNodeFixed (L : OnePoint (ZMod p) → Z) : Prop :=
  let T : Finset (OnePoint (ZMod p)) :=
    {((0 : ZMod p) : OnePoint _), ((1 : ZMod p) : OnePoint _), OnePoint.infty}
  ∀ u, J.interpolate (T.map e) (fun v => L (invFun e v)) (e u) = L u

-- Project 11 · P.M35418 · lines 46–51
/-- The remaining interpolation input on the chosen nodes at constant,
active weights. The archive supplies it for more general backgrounds. -/
def CenteredInterpolation : Prop :=
  ∀ L : OnePoint (ZMod p) → Z, (∀ v w, v ≠ w → L v ⊞₂ L w = 0) → J.ThreeNodeFixed e L →
    ∀ y : OnePoint K → Z, (∀ v ∈ N.map e, ∀ w, coneInner (y v) (L w) = 0) →
    ∀ ω : ℝ≥0, 2 ≤ N.card * (ω : ℝ) → ω ≤ 1 →
      let R := ProjectiveScore.response N
      J.interpolate (N.map e) (fun v => ω • L (invFun e v) ⊞₂ y v) (e s) =
        R.gain ω • L (R.direction ω s) ⊞₂ J.interpolate (N.map e) y (e s)

-- Project 11 · P.M47207 · lines 179–197
theorem indicator_of_centered (hst : s ≠ t) (orth : OrthogonalDirections D)
    (frames : ∀ I : Set ℝ, MeasurableSet I →
      ∃ F : IndicatorFrame D (I.indicator Real.toNNReal), J.ThreeNodeFixed e F.centered)
    (center : J.CenteredInterpolation e N s) :
    J.IndicatorLaw e N D s t := by
  let _ : Nontrivial (OnePoint (ZMod p)) := ⟨⟨s, t, hst⟩⟩
  intro I hm ω lo hi β hb hz
  obtain ⟨F, fixed⟩ := frames I hm
  let χ := I.indicator Real.toNNReal
  have hχ : ValidProfile p χ := ValidProfile.toNNReal.indicator hm
  have disjoint (μ : ℝ) : β μ * χ μ = 0 := by
    by_cases h : μ ∈ I
    · rw [hz μ h, zero_mul]
    · simp [χ, h]
  let R := ProjectiveScore.response N
  let y := fun v => (D (invFun e v)).point β
  let z := fun v => ω • F.centered (invFun e v) ⊞₂ y v
  have hy (v : OnePoint K) : IsConeOrthogonal F.axis F.inverse (y v) := F.compatible hb _
  have hz' (v : OnePoint K) : IsConeOrthogonal F.axis F.inverse (z v) :=
    ((F.parallel hχ _).smul_right ω).box F.opposite (hy v)
  have split (c : ℝ≥0) (v : OnePoint (ZMod p)) :
      c • (D v).point χ = c • F.centered v ⊞₂ (c / 2) • F.axis := by
    rw [← F.uncenter hχ v, smul_box, ← mul_smul, mul_one_div]
  have moved (v : OnePoint K) :
      ω • (D (invFun e v)).point χ ⊞₂ y v = z v ⊞₂ (ω / 2) • F.axis := by
    rw [split, IndicatorFrame.slide F.opposite ((F.parallel hχ _).smul_right ω) (hy v)]
  have core : J.interpolate (N.map e) z (e s) =
      R.gain ω • F.centered (R.direction ω s) ⊞₂ J.interpolate (N.map e) y (e s) :=
    center F.centered (fun _ _ h => F.centered_opposite hχ h) fixed y
      (fun _ _ w => F.disjoint orth hχ hb disjoint _ w) ω lo hi
  have weights : R.gain ω / 2 + R.common ω = N.card * (ω / 2) := by
    rw [ScalarResponse.common, ← add_div, add_tsub_cancel_of_le (R.bound ω), mul_div_assoc]
  have out := J.interpolate_orthogonal (N.map e) y (e s) F.opposite fun v _ => hy v
  have along := (F.parallel hχ (R.direction ω s)).smul_right (R.gain ω)
  change J.interpolate (N.map e) (fun v => ω • (D (invFun e v)).point χ ⊞₂ y v) (e s) =
    (R.common ω • ((D s).point χ ⊞₂ (D t).point χ) ⊞₂ R.gain ω • (D (R.direction ω s)).point χ) ⊞₂
      J.interpolate (N.map e) y (e s)
  rw [J.interpolate_congr (N.map e) _ (fun v => z v ⊞₂ (ω / 2) • F.axis) (e s) (fun v _ => moved v),
    J.interpolate_shift (N.map e) z (e s) F.opposite (fun v _ => hz' v) (fun _ => ω / 2),
    Finset.sum_const, nsmul_eq_mul, Finset.card_map, core, ← F.decompose hst, split,
    box_comm (R.common ω • F.axis), (along.translate_twice F.opposite _ _).1, weights,
    IndicatorFrame.slide F.opposite along out]

-- Project 11 · P.M68397 · lines 159–175
theorem split_of_centered (hst : s ≠ t) (orth : OrthogonalDirections D)
    (frames : ∀ I : Set ℝ, MeasurableSet I →
      ∃ F : IndicatorFrame D (I.indicator Real.toNNReal), J.ThreeNodeFixed e F.centered)
    (center : J.CenteredInterpolation e N s) {γ : ℝ → ℝ≥0} (hγ : ValidProfile p γ)
    (active : ∀ μ ∈ Set.Ico 1 (p : ℝ), γ μ = 0 ∨ 2 * μ ≤ N.card * (γ μ : ℝ) ∧ (γ μ : ℝ) ≤ μ) :
    J.profileValue e N D s γ = (D s).point (onProfile N.card γ) ⊞₂ (D t).point (offProfile γ) :=
  J.split_of_indicators e N D s t (orth hst)
    (J.indicator_of_centered e N D s t hst orth frames center) hγ active

end RationalAbcReading.Preliminary.Exchange.ProjectiveInterpolation
