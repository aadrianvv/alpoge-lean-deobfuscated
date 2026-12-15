import RationalAbc.IndicatorShift

/-!
# Two projective estimates for the active range

The four-point estimate for a probe gives the sharp distance bound for
interpolation. Separately, a section fixed by the three-node problem
detects a weighted centered direction. At those three nodes use the
two-node formula on the other pair. Elsewhere use the off-node test.
These arguments use no homogeneity of the probe in its point input.

Reading edition of Alpöge–Anonymous–Claude, project 11.
-/

open Function RationalAbcReading.Lifts RationalAbcReading.Lifts.MetricCone
open scoped NNReal ENNReal
noncomputable section

namespace RationalAbcReading.Preliminary.Exchange.ProjectiveInterpolation

variable {K Z Y : Type} [MetricSpace Z] [MetricCone Z] [HadamardSpace Z]
  [MetricSpace Y] [MetricCone Y] (J : ProjectiveInterpolation K Z Y)

-- Project 11 · P.M77331 · lines 33–35
def FourPointProbe : Prop :=
  ∀ v x x' u u', (J.probe v x u - J.probe v x' u) - (J.probe v x u' - J.probe v x' u') ≤
    dist x x' * dist u u'

-- Project 11 · P.M12300 · lines 51–53
theorem sharp_dist (four : J.FourPointProbe) (N : Finset (OnePoint K))
    (z w : OnePoint K → Z) (s : OnePoint K) :
    dist (J.interpolate N z s) (J.interpolate N w s) ≤ ∑ v ∈ N, dist (z v) (w v) := by
  let x := J.sectionOf N z
  let y := J.sectionOf N w
  have bound := Finset.sum_le_sum (s := N) fun v _ => four v (z v) (w v) x y
  simp only [Finset.sum_sub_distrib, ← Finset.sum_mul] at bound
  have hw := J.supports N w x (J.finite N z)
  have hz := J.supports N z y (J.finite N w)
  rw [coneInner_comm y x] at hz
  have sqBound : dist x y ^ 2 ≤ (∑ v ∈ N, dist (z v) (w v)) * dist x y := by
    rw [dist_sq_eq]
    dsimp only [x, y] at *
    linarith only [bound, hw, hz, J.attains N z, J.attains N w]
  have contract : dist (J.evaluate s x) (J.evaluate s y) ≤ dist x y := by
    apply le_of_sq_le_sq _ dist_nonneg
    rw [dist_sq_eq, dist_sq_eq, J.eval_norm, J.eval_norm]
    linarith only [J.eval_inner s x y]
  refine contract.trans ?_
  rcases (dist_nonneg : 0 ≤ dist x y).eq_or_lt with h | h
  · rw [← h]
    exact Finset.sum_nonneg fun _ _ => dist_nonneg
  · rw [pow_two] at sqBound
    exact le_of_mul_le_mul_right sqBound h

-- Project 11 · P.M12300 · lines 76–79
def PairFormula : Prop :=
  ∀ (T : Finset (OnePoint K)), T.card = 2 → ∀ z : OnePoint K → Z,
    (∀ v ∈ T, ∀ w ∈ T, v ≠ w → z v ⊞₂ z w = 0) → ∀ u, J.interpolate T z u = 0

variable {T : Finset (OnePoint K)} {L : OnePoint K → Z}

-- Project 11 · P.M43184 · lines 28–40
/-- The triple's section attains the probe bound at every point
where its value agrees with the prescribed family. -/
theorem triple_probe (pair : J.PairFormula) (card : T.card = 3)
    (op : ∀ v ∈ T, ∀ w ∈ T, v ≠ w → L v ⊞₂ L w = 0)
    (v : OnePoint K) (fixed : J.interpolate T L v = L v) :
    coneNorm (J.sectionOf T L) ^ 2 ≤ J.probe v (L v) (J.sectionOf T L) := by
  classical
  let y := J.sectionOf T L
  by_cases h : v ∈ T
  · have eq := pair (T.erase v) (by rw [Finset.card_erase_of_mem h, card]) L
      (fun a ha b hb => op a (Finset.mem_of_mem_erase ha) b (Finset.mem_of_mem_erase hb)) v
    have zero : J.sectionOf (T.erase v) L = 0 := by
      apply dist_eq_zero.mp
      change coneNorm _ = 0
      rw [← J.eval_norm v, ← interpolate, eq, coneNorm_zero]
    have test := J.supports (T.erase v) L y (J.finite T L)
    rw [zero, coneInner_zero_right] at test
    have main := J.attains T L
    rw [← Finset.add_sum_erase _ _ h] at main
    dsimp only [y] at test
    linarith only [test, main]
  · have test := J.off_nodes T L (by omega) v h 1 (by rw [card]; norm_num) one_ne_zero y
    change coneInner y y / ((1 : ℝ≥0) : ℝ) ≤ J.probe v ((1 : ℝ≥0)⁻¹ • J.interpolate T L v) y at test
    simpa only [NNReal.coe_one, div_one, coneInner_self, inv_one, one_smul, fixed] using test

theorem weighted_probe (pair : J.PairFormula) (card : T.card = 3)
    (op : ∀ v ∈ T, ∀ w ∈ T, v ≠ w → L v ⊞₂ L w = 0)
    (v : OnePoint K) (fixed : J.interpolate T L v = L v) {ω : ℝ≥0} (hi : ω ≤ 1) :
    (ω : ℝ) * coneNorm (J.sectionOf T L) ^ 2 ≤
      J.probe v (ω • L v) (J.sectionOf T L) := by
  have bound := J.probe_sub v (L v) (ω • L v) (J.sectionOf T L)
  have d := MetricCone.dist_smul_ray 1 ω (L v)
  rw [one_smul, NNReal.coe_one, abs_of_nonneg (sub_nonneg.2 (show (ω : ℝ) ≤ 1 from hi))] at d
  have n : coneNorm (L v) = coneNorm (J.sectionOf T L) := by rw [← fixed, interpolate, J.eval_norm]
  rw [d, ← coneNorm, n] at bound
  linarith only [bound, J.triple_probe pair card op v fixed]

end RationalAbcReading.Preliminary.Exchange.ProjectiveInterpolation
