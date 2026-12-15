import RationalAbc.SharpProbe
import RationalAbc.SliceGeometry

/-!
# Testing one slice in the presence of a disjoint background

At the three nodes, use the section interpolating the centered points.
A background profile disjoint from the slice pairs to zero with these
points. The common axis does too. The probe of the whole input is
therefore at least the probe of the weighted centered point.

After the cost of the test section is subtracted, its pairing with
the output is at least (kω − 2) times the squared centered norm.
Adding back half of the common-axis test gives the coefficient kω − 1
on the original ray. No formula for the background interpolant enters.

Reading edition of Alpöge–Anonymous–Claude, project 11.
-/

open Function MeasureTheory RationalAbcReading.Lifts RationalAbcReading.Lifts.MetricCone
open scoped NNReal ENNReal
noncomputable section

namespace RationalAbcReading.Preliminary.Exchange.ProjectiveInterpolation

variable {p : ℕ} [Fact p.Prime] {K Z Y : Type} [MetricSpace Z] [MetricCone Z] [HadamardSpace Z]
  [MetricSpace Y] [MetricCone Y] (J : ProjectiveInterpolation K Z Y)
  (e : OnePoint (ZMod p) ↪ OnePoint K) (N : Finset (OnePoint (ZMod p)))
  {D : OnePoint (ZMod p) → ProfileDirection p Z} (s : OnePoint (ZMod p))
  {χ β : ℝ → ℝ≥0} {ω : ℝ≥0} (F : IndicatorFrame D χ)

-- Project 11 · P.M47207 · lines 152–164
private theorem slice_section (pair : J.PairFormula)
    (hχ : ValidProfile p χ) (fixed : J.ThreeNodeFixed e F.centered) (hi : ω ≤ 1) :
    ∃ y : Y, J.cost y ≠ ∞ ∧ J.evaluate (e s) y = F.centered s ∧
      (J.cost y).toReal ≤ 2 * coneNorm (F.centered s) ^ 2 ∧
      (∀ v, (ω : ℝ) * coneNorm (F.centered s) ^ 2 ≤ J.probe (e v) (ω • F.centered v) y) ∧
      ∀ x, (∀ v, coneInner (F.centered v) x = 0) → 0 ≤ coneInner (J.constant x) y := by
  classical
  let T : Finset (OnePoint (ZMod p)) :=
    {((0 : ZMod p) : OnePoint _), ((1 : ZMod p) : OnePoint _), OnePoint.infty}
  let L := fun v => F.centered (invFun e v)
  let y := J.sectionOf (T.map e) L
  have card : (T.map e).card = 3 := by
    rw [Finset.card_map]
    exact Finset.card_eq_three.2 ⟨_, _, _, by simp, by simp, by simp, rfl⟩
  have left (v) : invFun e (e v) = v := leftInverse_invFun e.injective v
  have op : ∀ v ∈ T.map e, ∀ w ∈ T.map e, v ≠ w → L v ⊞₂ L w = 0 := by
    intro v hv w hw h
    obtain ⟨v, _, rfl⟩ := Finset.mem_map.1 hv
    obtain ⟨w, _, rfl⟩ := Finset.mem_map.1 hw
    simp only [L, left]
    exact F.centered_opposite hχ fun eq => h (congrArg e eq)
  have norm (v) : coneNorm (F.centered v) = coneNorm y := by
    rw [← fixed v, interpolate, J.eval_norm]
  refine ⟨y, J.finite _ _, fixed s, ?_, ?_, ?_⟩
  · have bound := J.cost_le (T.map e) L
    have sum : ∑ v ∈ T.map e, coneNorm (L v) = 3 * coneNorm y := by
      simp only [L, norm, Finset.sum_const, card, nsmul_eq_mul, Nat.cast_ofNat]
    change (J.cost y).toReal ≤ coneNorm y * (_ - coneNorm y) at bound
    rw [sum] at bound
    rw [norm]
    linarith
  · intro v
    have hv : J.interpolate (T.map e) L (e v) = L (e v) := (fixed v).trans (by simp [L, left])
    rw [norm]
    simpa only [L, left] using J.weighted_probe pair card op (e v) hv hi
  · intro x hx
    exact le_trans (by simp [L, hx]) (J.constant_test (T.map e) L x)

-- Project 11 · P.M47207 · lines 179–197
-- Here we prove a one-sided test in place of the full interpolation formula.
theorem slice_test (pair : J.PairFormula) (orth : OrthogonalDirections D)
    (hχ : ValidProfile p χ) (fixed : J.ThreeNodeFixed e F.centered)
    (hb : ValidProfile p β) (hz : ∀ μ, β μ * χ μ = 0) (hi : ω ≤ 1) :
    (N.card * (ω : ℝ) - 1) * coneNorm ((D s).point χ) ^ 2 ≤
      coneInner (J.profileValue e N D s (ω • χ + β)) ((D s).point χ) := by
  let _ : Nontrivial (OnePoint (ZMod p)) := ⟨⟨_, _, OnePoint.coe_ne_infty (0 : ZMod p)⟩⟩
  obtain ⟨y, fin, ev, cost, probe, test⟩ := J.slice_section e s F pair hχ fixed hi
  let z := fun v => (D (invFun e v)).point (ω • χ + β)
  have left (v) : invFun e (e v) = v := leftInverse_invFun e.injective v
  have bound (v) : (ω : ℝ) * coneNorm (F.centered s) ^ 2 ≤ J.probe (e v) (z (e v)) y := by
    have a := test ((D v).point β) fun w => by
      rw [coneInner_comm, F.disjoint orth hχ hb hz]
    have b := test ((ω / 2) • F.axis) fun w => by
      rw [coneInner_smul_right, coneInner_comm, (F.centered_geometry orth hχ w).1, mul_zero]
    dsimp only [z]
    rw [left, ProfileDirection.point_add _ (hχ.smul _) hb, ProfileDirection.point_smul _ hχ,
      ← F.uncenter hχ v, smul_box, ← mul_smul, mul_one_div,
      IndicatorFrame.slide F.opposite ((F.parallel hχ v).smul_right ω) (F.compatible hb v)]
    refine le_trans ?_ (J.probe_box _ _ _ _)
    refine le_trans ?_ (le_add_of_nonneg_right b)
    refine le_trans ?_ (J.probe_box _ _ _ _)
    exact (probe v).trans (le_add_of_nonneg_right a)
  have low := (J.supports (N.map e) z y fin).trans (J.eval_inner (e s) _ _)
  rw [ev, coneInner_comm, Finset.sum_map] at low
  have sum := Finset.sum_le_sum (s := N) fun v _ => bound v
  rw [Finset.sum_const, nsmul_eq_mul] at sum
  have ax (v) : (ω : ℝ) * coneNorm ((D s).point χ) ^ 2 ≤ coneInner (z (e v)) F.axis := by
    dsimp only [z]
    rw [left, ProfileDirection.point_add _ (hχ.smul _) hb, ProfileDirection.point_smul _ hχ, coneInner_comm]
    refine le_trans ?_ (coneInner_add_le_box _ _ _)
    rw [coneInner_smul_right, coneInner_comm F.axis, (F.axis_geometry orth hχ v).2,
      (D v).same_norm (D s) hχ, coneInner_comm F.axis]
    exact le_add_of_nonneg_right (F.axis_nonneg orth hχ hb v)
  have shift := J.inner_le (N.map e) z (e s) F.axis
  rw [Finset.sum_map] at shift
  have total := (Finset.sum_le_sum (s := N) fun v _ => ax v).trans shift
  rw [Finset.sum_const, nsmul_eq_mul] at total
  change _ ≤ coneInner (J.interpolate (N.map e) z (e s)) _
  apply le_trans _ (show _ ≤ coneInner (J.interpolate (N.map e) z (e s)) ((D s).point χ)
    from (coneInner_add_le_box _ _ _).trans_eq (congrArg _ (F.uncenter hχ s)))
  rw [coneInner_smul_right]
  push_cast
  change _ ≤ coneInner (J.interpolate (N.map e) z (e s)) (F.centered s) at low
  have norm := (F.centered_geometry orth hχ s).2
  have scaled := congrArg (fun x : ℝ => (N.card : ℝ) * ω * x) norm
  linarith only [sum, low, cost, total, norm, scaled]

end RationalAbcReading.Preliminary.Exchange.ProjectiveInterpolation
