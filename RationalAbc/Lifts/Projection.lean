import RationalAbc.Lifts.MetricCone
import RationalAbc.Lifts.ConvexBalls
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Topology.MetricSpace.Lipschitz

/-!
# Closest-point projection in Hadamard spaces

Reading edition of Alpöge–Anonymous–Claude, project 11. The inputs include
`P.M03765`, `P.M08623` and the projection estimates used in `P.M29940`.

The CN inequality controls the distance between two approximate minimizers.
Completeness then gives a closest point. Geodesic convexity lets us compare
this point with every short step toward another point of the set. This gives
the Pythagorean inequality and proves uniqueness.

The four-point inequality first bounds the sum of the squared diagonals by
the sum of the squared sides. Subdivision improves this bound to the sharp
Reshetnyak inequality. Together with the two projection inequalities, it
shows that projection is 1-Lipschitz.

The subdivision argument is an alternative to the archive’s one-step
weighted split in P.M77540. The minimization proof specializes P.M17783
to squared distance. Only the Hadamard metric is needed.
-/

open Filter Topology Set

noncomputable section

namespace RationalAbcReading.Lifts.HadamardSpace

variable {X : Type*} [MetricSpace X] [HadamardSpace X]

section Convexity

-- Project 11 · P.M08252 · lines 25–31
/-- A closed convex set contains the canonical midpoint of its points.
This is the only convexity property needed to prove existence. -/
theorem ClosedConvex.mid_mem {K : Set X} (hK : ClosedConvex K)
    {x y : X} (hx : x ∈ K) (hy : y ∈ K) : mid x y ∈ K :=
  hK.convex x hx y hy (1 / 2) ⟨by norm_num, by norm_num⟩

-- Project 11 · P.M08623 · lines 27–32
-- Project 11 · P.M03765 · lines 74–75
/-- A closed convex subset inherits the Hadamard property.

Closedness gives completeness for the induced metric. The ambient
midpoint belongs to the subset and satisfies the same CN inequality
against every point of the subset. -/
theorem ClosedConvex.hadamardSpace {K : Set X} (hK : ClosedConvex K) :
    HadamardSpace K where
  toCompleteSpace := hK.closed.completeSpace_coe
  exists_midpoint x y := by
    refine ⟨⟨mid (x : X) (y : X), hK.mid_mem x.2 y.2⟩, ?_⟩
    intro z
    change dist (z : X) (mid (x : X) (y : X)) ^ 2 ≤
      (dist (z : X) (x : X) ^ 2 + dist (z : X) (y : X) ^ 2) / 2 -
        dist (x : X) (y : X) ^ 2 / 4
    unfold mid
    have h := cn_inequality (x : X) (y : X) (z : X)
      (t := 1 / 2) ⟨by norm_num, by norm_num⟩
    linarith

end Convexity

section Quadrilateral

-- Project 11 · P.M77540 · lines 104–108
-- Project 11 · P.M03765 · lines 43–45
/-- The CAT(0) quadrilateral inequality.

Take the midpoint of the first diagonal. Apply CN from the two remaining
vertices. The triangle inequality through the midpoint bounds the second
diagonal. The elementary inequality `(r + s)² ≤ 2r² + 2s²` then removes
the midpoint distances. -/
theorem quadrilateral_inequality (a b c d : X) :
    dist a c ^ 2 + dist b d ^ 2 ≤
      dist a b ^ 2 + dist b c ^ 2 + dist c d ^ 2 + dist d a ^ 2 := by
  let m := mid a c
  have hb : dist b m ^ 2 ≤
      (dist b a ^ 2 + dist b c ^ 2) / 2 - dist a c ^ 2 / 4 := by
    change dist b (geodesic a c (1 / 2)) ^ 2 ≤ _
    have h := cn_inequality a c b (t := 1 / 2)
      ⟨by norm_num, by norm_num⟩
    linarith
  have hd : dist d m ^ 2 ≤
      (dist d a ^ 2 + dist d c ^ 2) / 2 - dist a c ^ 2 / 4 := by
    change dist d (geodesic a c (1 / 2)) ^ 2 ≤ _
    have h := cn_inequality a c d (t := 1 / 2)
      ⟨by norm_num, by norm_num⟩
    linarith
  have htri : dist b d ≤ dist b m + dist d m := by
    simpa only [dist_comm m d] using dist_triangle b m d
  have hsq := pow_le_pow_left₀ dist_nonneg htri 2
  rw [dist_comm b a] at hb
  rw [dist_comm d c] at hd
  nlinarith [sq_nonneg (dist b m - dist d m)]

-- Subdivision proof helper for Project 11 · P.M03765 · lines 21–23
-- Compare the weighted proof in Project 11 · P.M77540 · lines 110–123
/-- One subdivision step improves a uniform four-point error bound.

Write `a` and `b` for the lengths of the two segments, with `b ≤ a`.
The four-point expression is additive when we split either segment.

If `a ≥ 2b`, bisect the longer segment. The total squared-length error
falls to at most four fifths of its previous value.

If `b ≤ a ≤ 2b`, cut off a segment of length `b`. The quadrilateral
inequality is already sharp for that equal-length pair. Only the remaining
pair contributes an error. This also gives the factor four fifths. -/
private theorem reshetnyak_improve_ordered (e : ℝ) (he : 0 ≤ e)
    (h : ∀ x x' y y' : X,
      dist x y' ^ 2 + dist x' y ^ 2 - dist x y ^ 2 - dist x' y' ^ 2 ≤
        2 * dist x x' * dist y y' +
          e * (dist x x' ^ 2 + dist y y' ^ 2))
    (x x' y y' : X) (hle : dist y y' ≤ dist x x') :
    dist x y' ^ 2 + dist x' y ^ 2 - dist x y ^ 2 - dist x' y' ^ 2 ≤
      2 * dist x x' * dist y y' +
        (4 / 5 * e) * (dist x x' ^ 2 + dist y y' ^ 2) := by
  have ha : 0 ≤ dist x x' := dist_nonneg
  have hb : 0 ≤ dist y y' := dist_nonneg
  by_cases hlarge : 2 * dist y y' ≤ dist x x'
  · let m := mid x x'
    have ht : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 :=
      ⟨by norm_num, by norm_num⟩
    have hl : dist x m = 1 / 2 * dist x x' :=
      dist_geodesic_left x x' ht
    have hr : dist m x' = (1 - 1 / 2) * dist x x' :=
      dist_geodesic_right x x' ht
    have h₁ := h x m y y'
    have h₂ := h m x' y y'
    rw [hl] at h₁
    rw [hr] at h₂
    have hs := pow_le_pow_left₀ (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hb)
      hlarge 2
    have herr : 0 ≤ e * (dist x x' ^ 2 - 4 * dist y y' ^ 2) :=
      mul_nonneg he (by nlinarith)
    nlinarith
  · have hpos : 0 < dist x x' := by
      by_contra hzero
      have hz : dist x x' ≤ 0 := le_of_not_gt hzero
      exact hlarge (by linarith)
    let t := dist y y' / dist x x'
    have ht : t ∈ Icc (0 : ℝ) 1 := by
      refine ⟨div_nonneg hb ha, ?_⟩
      exact (div_le_iff₀ hpos).2 (by simpa using hle)
    let m := geodesic x x' t
    have hmul : t * dist x x' = dist y y' :=
      div_mul_cancel₀ _ hpos.ne'
    have hl : dist x m = dist y y' := by
      change dist x (geodesic x x' t) = _
      rw [dist_geodesic_left x x' ht, hmul]
    have hr : dist m x' = dist x x' - dist y y' := by
      change dist (geodesic x x' t) x' = _
      rw [dist_geodesic_right x x' ht, ← hmul]; ring
    have h₁ := quadrilateral_inequality x m y' y
    rw [hl, dist_comm y' y, dist_comm y x] at h₁
    have h₂ := h m x' y y'
    rw [hr] at h₂
    have hsmall : dist x x' ≤ 2 * dist y y' :=
      (lt_of_not_ge hlarge).le
    have hprod : 0 ≤ (dist x x' - dist y y') *
        (2 * dist y y' - dist x x') :=
      mul_nonneg (sub_nonneg.2 hle) (sub_nonneg.2 hsmall)
    have herr : 0 ≤ e *
        (4 / 5 * (dist x x' ^ 2 + dist y y' ^ 2) -
          ((dist x x' - dist y y') ^ 2 + dist y y' ^ 2)) := by
      refine mul_nonneg he ?_
      nlinarith [sq_nonneg (dist x x'), sq_nonneg (dist y y'),
        mul_nonneg ha hb]
    nlinarith

-- Subdivision proof helper for Project 11 · P.M03765 · lines 21–23
/-- Iterated subdivision gives a geometric sequence of four-point bounds.

The initial estimate follows from the quadrilateral inequality. Symmetry
lets each subdivision act on the longer segment. The error factor is
independent of the four points, so the induction applies to every piece. -/
private theorem reshetnyak_approx (n : ℕ) (x x' y y' : X) :
    dist x y' ^ 2 + dist x' y ^ 2 - dist x y ^ 2 - dist x' y' ^ 2 ≤
      2 * dist x x' * dist y y' +
        (4 / 5 : ℝ) ^ n * (dist x x' ^ 2 + dist y y' ^ 2) := by
  induction n generalizing x x' y y' with
  | zero =>
    have h := quadrilateral_inequality x x' y' y
    rw [dist_comm y' y, dist_comm y x] at h
    rw [pow_zero, one_mul]
    linarith [mul_nonneg (dist_nonneg : 0 ≤ dist x x')
      (dist_nonneg : 0 ≤ dist y y')]
  | succ n ih =>
    have he : 0 ≤ (4 / 5 : ℝ) ^ n := pow_nonneg (by norm_num) _
    rw [pow_succ' (4 / 5 : ℝ) n]
    rcases le_total (dist y y') (dist x x') with h | h
    · exact reshetnyak_improve_ordered ((4 / 5 : ℝ) ^ n) he ih x x' y y' h
    · have hswap :=
        reshetnyak_improve_ordered ((4 / 5 : ℝ) ^ n) he ih y y' x x' h
      rw [dist_comm y x', dist_comm y' x, dist_comm y x,
        dist_comm y' x',
        add_comm (dist x' y ^ 2) (dist x y' ^ 2),
        mul_right_comm (2 : ℝ) (dist y y') (dist x x'),
        add_comm (dist y y' ^ 2) (dist x x' ^ 2)] at hswap
      exact hswap

-- Project 11 · P.M03765 · lines 21–23
/-- Reshetnyak's four-point inequality in its sharp product form.

The squared-distance difference is additive under subdivision. The
preceding estimates bound its excess over `2 · d(x,x') · d(y,y')` by
a fixed quantity times `(4/5)ⁿ`. Taking the limit removes the excess. -/
theorem reshetnyak_inequality (x x' y y' : X) :
    dist x y' ^ 2 + dist x' y ^ 2 - dist x y ^ 2 - dist x' y' ^ 2 ≤
      2 * dist x x' * dist y y' := by
  have hp : Tendsto (fun n : ℕ => (4 / 5 : ℝ) ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hlim := (hp.mul_const (dist x x' ^ 2 + dist y y' ^ 2)).const_add
    (2 * dist x x' * dist y y')
  rw [zero_mul, add_zero] at hlim
  exact le_of_tendsto_of_tendsto' tendsto_const_nhds hlim
    (fun n => reshetnyak_approx n x x' y y')

end Quadrilateral

section ProjectionExistence

-- Project 11 · P.M17783 · lines 31–38
-- Project 11 · P.M08252 · lines 22–24
/-- The midpoint estimate controls the separation of two competitors.

If `r` is a lower bound for squared distance to `K`, then the midpoint
also has squared distance at least `r`. CN converts this lower bound into
an upper bound for the squared distance between the competitors. -/
private theorem minimizing_pair_bound {K : Set X} (hK : ClosedConvex K)
    (z : X) {r : ℝ} (hr : ∀ u ∈ K, r ≤ dist z u ^ 2)
    {x y : X} (hx : x ∈ K) (hy : y ∈ K) :
    dist x y ^ 2 ≤ 2 * (dist z x ^ 2 - r) + 2 * (dist z y ^ 2 - r) := by
  have hmid := hr _ (hK.mid_mem hx hy)
  unfold mid at hmid
  have hcn := cn_inequality x y z (t := 1 / 2)
    ⟨by norm_num, by norm_num⟩
  linarith

-- Project 11 · P.M17783 · lines 31–38
-- Project 11 · P.M17783 · lines 39–64
/-- A minimizing sequence is Cauchy without any compactness assumption.

Once both squared distances are within `ε² / 4` of the infimum, the
midpoint estimate puts the two competitors within distance `ε`. -/
private theorem minimizing_cauchySeq {K : Set X} (hK : ClosedConvex K)
    (z : X) {r : ℝ} (hr : ∀ u ∈ K, r ≤ dist z u ^ 2)
    {x : ℕ → X} (hx : ∀ n, x n ∈ K)
    (hlim : Tendsto (fun n => dist z (x n) ^ 2) atTop (𝓝 r)) :
    CauchySeq x := by
  rw [Metric.cauchySeq_iff]
  intro ε hε
  have hpos : 0 < ε ^ 2 / 4 := by positivity
  have hev : ∀ᶠ n in atTop, dist z (x n) ^ 2 < r + ε ^ 2 / 4 :=
    hlim.eventually (gt_mem_nhds (by linarith))
  obtain ⟨N, hN⟩ := eventually_atTop.1 hev
  refine ⟨N, ?_⟩
  intro m hm n hn
  have hpair := minimizing_pair_bound hK z hr (hx m) (hx n)
  have hsq : dist (x m) (x n) ^ 2 < ε ^ 2 := by
    linarith [hN m hm, hN n hn]
  by_contra h
  exact (not_le_of_gt hsq)
    (pow_le_pow_left₀ hε.le (le_of_not_gt h) 2)

-- Project 11 · P.M17783 · lines 39–64
-- Project 11 · P.M17783 · lines 65–78
-- Project 11 · P.M53316 · lines 17–19
/-- Every nonempty closed convex set contains a closest point.

We minimize squared distance because CN controls its midpoint defect.
Choose competitors with errors below `1 / (n + 1)`. Their errors tend
to zero, so the midpoint estimate makes the sequence Cauchy. Completeness
gives its limit, and closedness keeps the limit in the set. Continuity of
distance transfers the infimum to that limit. -/
theorem exists_closestPoint {K : Set X} (hK : ClosedConvex K) (z : X) :
    ∃ p ∈ K, ∀ u ∈ K, dist z p ≤ dist z u := by
  let S : Set ℝ := (fun u : X => dist z u ^ 2) '' K
  let r := sInf S
  have hne : S.Nonempty := hK.nonempty.image _
  have hbd : BddBelow S := by
    refine ⟨0, ?_⟩
    rintro _ ⟨u, _, rfl⟩
    exact sq_nonneg _
  have hr : ∀ u ∈ K, r ≤ dist z u ^ 2 := by
    intro u hu
    exact csInf_le hbd ⟨u, hu, rfl⟩
  have happ : ∀ n : ℕ, ∃ u ∈ K,
      dist z u ^ 2 < r + 1 / ((n : ℝ) + 1) := by
    intro n
    have hpos : 0 < 1 / ((n : ℝ) + 1) := by positivity
    obtain ⟨s, hs, hlt⟩ := exists_lt_of_csInf_lt hne
      (show sInf S < r + 1 / ((n : ℝ) + 1) from
        lt_add_of_pos_right r hpos)
    obtain ⟨u, hu, rfl⟩ := hs
    exact ⟨u, hu, hlt⟩
  choose x hx hxlt using happ
  have herr : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hupper : Tendsto (fun n : ℕ => r + 1 / ((n : ℝ) + 1))
      atTop (𝓝 r) := by
    simpa only [add_zero] using herr.const_add r
  have hlim : Tendsto (fun n => dist z (x n) ^ 2) atTop (𝓝 r) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hupper
      (fun n => hr _ (hx n)) (fun n => (hxlt n).le)
  obtain ⟨p, hp⟩ :=
    cauchySeq_tendsto_of_complete (minimizing_cauchySeq hK z hr hx hlim)
  have hpK : p ∈ K :=
    hK.closed.mem_of_tendsto hp (.of_forall hx)
  have hdist : Tendsto (fun n => dist z (x n) ^ 2)
      atTop (𝓝 (dist z p ^ 2)) :=
    (tendsto_const_nhds.dist hp).pow 2
  have heq : dist z p ^ 2 = r := tendsto_nhds_unique hdist hlim
  refine ⟨p, hpK, ?_⟩
  intro u hu
  exact le_of_sq_le_sq (heq.le.trans (hr u hu)) dist_nonneg

-- Project 11 · P.M17783 · lines 16–30
-- Project 11 · P.M17783 · lines 70–78
/-- The Pythagorean inequality for any closest point.

Compare `p` with the geodesic point at parameter `t > 0` toward `u`.
Minimality and CN give
`d(z,p)² + (1 - t) d(p,u)² ≤ d(z,u)²`
after cancellation of the positive factor `t`. Letting `t` tend to zero
recovers the full squared distance from `p` to `u`. -/
theorem pythagorean_of_minimal {K : Set X} (hK : ClosedConvex K)
    {z p : X} (hp : p ∈ K) (hmin : ∀ v ∈ K, dist z p ≤ dist z v)
    {u : X} (hu : u ∈ K) :
    dist z p ^ 2 + dist p u ^ 2 ≤ dist z u ^ 2 := by
  have hstep : ∀ t : ℝ, 0 < t → t ≤ 1 →
      dist z p ^ 2 + (1 - t) * dist p u ^ 2 ≤ dist z u ^ 2 := by
    intro t ht ht1
    have htI : t ∈ Icc (0 : ℝ) 1 := ⟨ht.le, ht1⟩
    have hmem := hK.convex p hp u hu t htI
    have hsq := pow_le_pow_left₀ dist_nonneg (hmin _ hmem) 2
    have hcn := cn_inequality p u z htI
    apply le_of_mul_le_mul_left _ ht
    linarith
  have ht : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hlim := ((ht.const_sub 1).mul_const (dist p u ^ 2)).const_add
    (dist z p ^ 2)
  rw [sub_zero, one_mul] at hlim
  refine le_of_tendsto_of_tendsto' hlim tendsto_const_nhds ?_
  intro n
  apply hstep
  · positivity
  · exact (div_le_iff₀ (by positivity : 0 < (n : ℝ) + 1)).2
      (by simp)

-- Project 11 · P.M89110 · lines 24–31
-- Project 11 · P.M17783 · lines 23–30
/-- A closest point is unique. If another point has the same minimum
distance, the Pythagorean inequality forces their separation to vanish. -/
theorem closestPoint_unique {K : Set X} (hK : ClosedConvex K)
    {z p q : X} (hp : p ∈ K) (hq : q ∈ K)
    (hpmin : ∀ u ∈ K, dist z p ≤ dist z u)
    (hqmin : ∀ u ∈ K, dist z q ≤ dist z u) : p = q := by
  have hpy := pythagorean_of_minimal hK hp hpmin hq
  have hsq := pow_le_pow_left₀ dist_nonneg (hqmin p hp) 2
  have hz : dist p q ^ 2 = 0 :=
    le_antisymm (by linarith) (sq_nonneg _)
  exact eq_of_dist_eq_zero ((pow_eq_zero_iff two_ne_zero).1 hz)

-- Project 11 · P.M89110 · lines 24–31
/-- The closest-point theorem in existence-and-uniqueness form. -/
theorem existsUnique_closestPoint {K : Set X} (hK : ClosedConvex K) (z : X) :
    ∃! p : X, p ∈ K ∧ ∀ u ∈ K, dist z p ≤ dist z u := by
  obtain ⟨p, hp, hmin⟩ := exists_closestPoint hK z
  refine ⟨p, ⟨hp, hmin⟩, ?_⟩
  intro q hq
  exact closestPoint_unique hK hq.1 hp hq.2 hmin

end ProjectionExistence

section Projection

-- Project 11 · P.M53316 · lines 17–19
-- Project 11 · P.M17783 · lines 70–78
/-- The closest-point projection onto `K`.

The definition keeps the set and point as its only explicit arguments.
For a nonempty closed convex set, uniqueness makes the choice canonical.
For other sets, the input point supplies a total fallback value. -/
def proj (K : Set X) (z : X) : X := by
  classical
  exact if hK : ClosedConvex K then (exists_closestPoint hK z).choose else z

variable {K : Set X}

-- Project 11 · P.M89110 · lines 13–22
/-- Projection belongs to the set and minimizes distance there. -/
theorem proj_spec (hK : ClosedConvex K) (z : X) :
    proj K z ∈ K ∧ ∀ u ∈ K, dist z (proj K z) ≤ dist z u := by
  classical
  unfold proj
  rw [dite_eq_left hK]
  exact (exists_closestPoint hK z).choose_spec

-- Project 11 · P.M89110 · lines 17–17
/-- The projected point is an admissible competitor for every other
projection onto the same set. -/
theorem proj_mem (hK : ClosedConvex K) (z : X) : proj K z ∈ K :=
  (proj_spec hK z).1

-- Project 11 · P.M89110 · lines 19–22
/-- Projection realizes the minimum distance to the set. -/
theorem dist_proj_le (hK : ClosedConvex K) (z : X) {u : X} (hu : u ∈ K) :
    dist z (proj K z) ≤ dist z u :=
  (proj_spec hK z).2 u hu

-- Project 11 · P.M89110 · lines 13–16
/-- The CN projection inequality.

The squared distance to any competitor pays for both the distance to
the projection and the squared separation from the projection. -/
theorem proj_inequality (hK : ClosedConvex K) (z : X) {u : X} (hu : u ∈ K) :
    dist z (proj K z) ^ 2 + dist (proj K z) u ^ 2 ≤ dist z u ^ 2 :=
  pythagorean_of_minimal hK (proj_mem hK z) (proj_spec hK z).2 hu

-- Project 11 · P.M89110 · lines 24–31
/-- Membership and the Pythagorean inequality characterize projection.

The reverse implication follows because the second square is nonnegative.
Thus the inequality implies minimality, and uniqueness identifies the point. -/
theorem eq_proj_iff (hK : ClosedConvex K) (z p : X) :
    p = proj K z ↔
      p ∈ K ∧ ∀ u ∈ K, dist z p ^ 2 + dist p u ^ 2 ≤ dist z u ^ 2 := by
  constructor
  · rintro rfl
    exact ⟨proj_mem hK z, fun _ hu => proj_inequality hK z hu⟩
  · rintro ⟨hp, hpy⟩
    refine closestPoint_unique hK hp (proj_mem hK z) ?_ (proj_spec hK z).2
    intro u hu
    exact le_of_sq_le_sq (by linarith [hpy u hu, sq_nonneg (dist p u)])
      dist_nonneg

-- Project 11 · P.M89110 · lines 32–34
/-- Projection fixes every point of the set. Such a point already has
the smallest possible distance to itself. -/
theorem proj_eq_self (hK : ClosedConvex K) {z : X} (hz : z ∈ K) :
    proj K z = z := by
  have h := dist_proj_le hK z hz
  rw [dist_self] at h
  exact (eq_of_dist_eq_zero (le_antisymm h dist_nonneg)).symm

-- Project 11 · P.M89110 · lines 27–34
/-- Applying projection twice leaves the first projection unchanged. -/
theorem proj_idempotent (hK : ClosedConvex K) (z : X) :
    proj K (proj K z) = proj K z :=
  proj_eq_self hK (proj_mem hK z)

-- Uses Project 11 · P.M03765 · lines 21–23
-- Project 11 · P.M89110 · lines 53–64
/-- Closest-point projection does not increase distance.

Apply the projection inequality at each input with the other projection
as competitor. Their sum bounds twice the squared distance between the
projections by a four-point difference. Reshetnyak bounds that difference
by the product of the input and output distances. Cancellation is valid
when the output distance is positive. The zero case is immediate. -/
theorem dist_proj_proj_le (hK : ClosedConvex K) (x y : X) :
    dist (proj K x) (proj K y) ≤ dist x y := by
  have hx := proj_inequality hK x (proj_mem hK y)
  have hy := proj_inequality hK y (proj_mem hK x)
  rw [dist_comm (proj K y) (proj K x)] at hy
  have hfour := reshetnyak_inequality x y (proj K x) (proj K y)
  have hsq : dist (proj K x) (proj K y) ^ 2 ≤
      dist x y * dist (proj K x) (proj K y) := by
    nlinarith
  rcases eq_or_lt_of_le (dist_nonneg : 0 ≤ dist (proj K x) (proj K y)) with
    hz | hpos
  · rw [← hz]
    exact dist_nonneg
  · apply le_of_mul_le_mul_right _ hpos
    simpa only [sq] using hsq

-- Uses Project 11 · P.M03765 · lines 21–23
-- Project 11 · P.M89110 · lines 53–64
/-- Projection onto a nonempty closed convex set is 1-Lipschitz.
This form allows direct composition with other Lipschitz maps. -/
theorem lipschitzWith_proj (hK : ClosedConvex K) :
    LipschitzWith 1 (proj K) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  simpa using dist_proj_proj_le hK x y

-- Project 11 · P.M29940 · lines 19–24
-- Project 11 · P.M29940 · lines 38–39
/-- A mixed projection estimate for squared-distance arguments.

Apply the quadrilateral inequality to `u`, its projection, the projection
of `y`, and `y`. The projection inequality at `y` bounds the other diagonal from
below by the squared residual at `y` plus the squared gap between the projections.
The remaining bound uses only the residual at `u` and the input distance. -/
theorem dist_proj_sq_le (hK : ClosedConvex K) (u y : X) :
    dist u (proj K y) ^ 2 ≤ dist u (proj K u) ^ 2 + dist u y ^ 2 := by
  have hfour := quadrilateral_inequality u (proj K u) (proj K y) y
  have hangle := proj_inequality hK y (proj_mem hK u)
  rw [dist_comm (proj K u) y, dist_comm (proj K u) (proj K y),
    dist_comm (proj K y) y, dist_comm y u] at hfour
  linarith

end Projection

end RationalAbcReading.Lifts.HadamardSpace
