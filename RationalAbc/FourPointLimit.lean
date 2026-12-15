import RationalAbc.OffNodes
import RationalAbc.SharpProbe
import RationalAbc.Lifts.ConePairing

/-!
# Obtaining the four-point estimate from finite probes

At length q, a fibre input is represented by q shifted copies and
a finite section by its q-coordinate filtration. Both distances scale
by at most √q. A difference of probes is a limit of differences of
pairings divided by q, so these factors cancel exactly.

We use the archived realization and convergence laws as inputs.
The stage estimate then extends to all sections by approximating
both arguments at the same stage.

Reading edition of Alpöge–Anonymous–Claude, project 11.
-/

open Filter Topology RationalAbcReading.Lifts RationalAbcReading.Lifts.MetricCone
open scoped NNReal
noncomputable section

namespace RationalAbcReading.Preliminary.Exchange.ProjectiveInterpolation

variable {K Z Y C : Type} [MetricSpace Z] [MetricCone Z] [HadamardSpace Z]
  [MetricSpace Y] [MetricCone Y] (J : ProjectiveInterpolation K Z Y)
  (realize : ℕ → C → Y)

-- Project 11 · P.M41177 · lines 52–56
-- Project 11 · P.M41269 · lines 17–23
-- Project 11 · P.M77331 · lines 33–35
theorem four_point_of_dense
    (right : ∀ v x y y', J.probe v x y - J.probe v x y' ≤ coneNorm x * dist y y')
    (dense : ∀ y y', ∀ ε : ℝ, 0 < ε → ∃ f c c',
      dist y (realize f c) ≤ ε ∧ dist y' (realize f c') ≤ ε)
    (finite : ∀ v z z' f c c',
      (J.probe v z (realize f c) - J.probe v z' (realize f c)) -
        (J.probe v z (realize f c') - J.probe v z' (realize f c')) ≤
          dist z z' * dist (realize f c) (realize f c')) :
    J.FourPointProbe := by
  intro v z z' y y'
  choose f c c' h h' using fun n : ℕ => dense y y' _ (Nat.one_div_pos_of_nat (n := n))
  have pair {u : Y} {a : ℕ → C}
      (e : ∀ n, dist u (realize (f n) (a n)) ≤ 1 / ((n : ℝ) + 1)) :
      Tendsto (fun n => realize (f n) (a n)) atTop (𝓝 u) :=
    tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg)
      (fun n => (dist_comm _ _).trans_le (e n)) tendsto_one_div_add_atTop_nhds_zero_nat)
  have diff {u : Y} {a : ℕ → C}
      (hu : Tendsto (fun n => realize (f n) (a n)) atTop (𝓝 u)) :
      Tendsto (fun n => J.probe v z (realize (f n) (a n)) - J.probe v z' (realize (f n) (a n)))
        atTop (𝓝 (J.probe v z u - J.probe v z' u)) :=
    (probe_tendsto J.probe J.probe_sub right v tendsto_const_nhds hu).sub
      (probe_tendsto J.probe J.probe_sub right v tendsto_const_nhds hu)
  exact le_of_tendsto_of_tendsto' ((diff (pair h)).sub (diff (pair h')))
    (((pair h).dist (pair h')).const_mul _) fun n => finite v z z' (f n) (c n) (c' n)

-- Project 11 · P.M17947 · lines 74–76
-- Project 11 · P.M74142 · lines 31–35
-- Project 11 · P.M74262 · lines 34–44, 66–74
-- Project 11 · P.M67200 · lines 83–91, 117–122
/-- The input copies grow exactly by √q. On the section side it
suffices to bound the norm and give a lower bound on the pairing.
The scale Q is the common rescaling at the chosen stage. -/
theorem four_point_at_stage
    (X : ℕ → Type) [∀ q, MetricSpace (X q)] [∀ q, MetricCone (X q)] [∀ q, HadamardSpace (X q)]
    (A : ∀ q, Z → X q) (B : ∀ q, C → X q) (v : OnePoint K) (f : ℕ)
    (Q : ℝ≥0) (pos : 0 < Q)
    (copies : ∀ q z z', dist (A q z) (A q z') = √q * dist z z')
    (sq : ∀ q c, coneNorm (B q c) ^ 2 ≤ q * coneNorm (realize f c) ^ 2)
    (inner : ∀ q c c', q * coneInner (realize f c) (realize f c') ≤ coneInner (B q c) (B q c'))
    (limit : ∀ c z z', Tendsto (fun q : ℕ =>
      (coneInner (A q (Q • z)) (B q c) - coneInner (A q (Q • z')) (B q c)) / q)
      atTop (𝓝 ((Q : ℝ) * (J.probe v z (realize f c) - J.probe v z' (realize f c)))))
    (z z' : Z) (c c' : C) :
    (J.probe v z (realize f c) - J.probe v z' (realize f c)) -
      (J.probe v z (realize f c') - J.probe v z' (realize f c')) ≤
        dist z z' * dist (realize f c) (realize f c') := by
  apply le_of_mul_le_mul_left _ (NNReal.coe_pos.2 pos)
  rw [mul_sub]
  apply le_of_tendsto ((limit c z z').sub (limit c' z z'))
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with q hq
  have con : dist (B q c) (B q c') ≤ √q * dist (realize f c) (realize f c') := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg q), dist_sq_eq, dist_sq_eq]
    linarith only [sq q c, sq q c', inner q c c']
  have bound := (coneInner_four_point_bound (A q (Q • z)) (A q (Q • z')) (B q c) (B q c')).trans
    (mul_le_mul_of_nonneg_left con dist_nonneg)
  rw [copies, MetricCone.dist_smul, mul_mul_mul_comm, ← pow_two, Real.sq_sqrt (Nat.cast_nonneg q)] at bound
  simp only [← sub_div, div_le_iff₀ (Nat.cast_pos.2 hq : (0 : ℝ) < q)]
  linarith only [bound]

end RationalAbcReading.Preliminary.Exchange.ProjectiveInterpolation
