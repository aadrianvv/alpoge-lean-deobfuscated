import RationalAbc.Lifts.GeodesicOrbits
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Logic.Equiv.Bool
import Mathlib.Tactic.NthRewrite

/-!
# Rays, cube diagonals and recursive means

For a ray γ starting at p, the source uses the quotient
Q(t) = (d(p,γ(t))² − d(x,γ(t))²) / (2t).
P.M98918 adds d(x,p)² / (2t) and proves that this corrected quotient
decreases weakly on positive t. A triangle inequality bounds it below.
The correction tends to zero, so Q converges too. The four-point
inequality controls differences between the limits along two rays.
P.M14695 passes geodesic concavity from the finite quotients to the
limit. The sign here agrees with the negative of the usual distance
Busemann function multiplied by the speed.

P.M58648 sums over all vertices of a Boolean cube. The sum of squared
antipodal distances is bounded by the sum of squared edge lengths.
Both sums count both orientations. Split according to the first bit,
apply the quadrilateral inequality across the two faces, and induct.

P.M29940 collects those estimates with the projection and orbit laws.
For a deterministic sequence in a ball of radius r about p, an extra
Pythagorean inequality at every step gives squared error at most
r² / (n + 1) for the recursive mean of the first n + 1 points.
-/

noncomputable section

/-! ## Convergence and comparison of ray quotients (P.M98918) -/

section
open Filter Topology Set
open scoped NNReal
namespace RationalAbcReading.Lifts
namespace HadamardSpace
variable {X : Type*} [MetricSpace X] {γ γ' : ℝ≥0 → X} {c c' : ℝ}

def squaredDistanceQuotient (γ : ℝ≥0 → X) (n : X) (t : ℝ≥0) : ℝ := (dist (γ 0) (γ t) ^ 2 - dist n (γ t) ^ 2) / (2 * t)

theorem squaredDistanceLimit_eq_of_tendsto {n : X} {b : ℝ} (h : Tendsto (squaredDistanceQuotient γ n) atTop (𝓝 b)) : squaredDistanceLimit γ n = b := h.limUnder_eq

theorem isometry_squaredDistanceLimit {Y : Type*} [MetricSpace Y] {g : X → Y} (hg : Isometry g) (γ : ℝ≥0 → X) (n : X) :
    squaredDistanceLimit (fun t => g (γ t)) (g n) = squaredDistanceLimit γ n := by
  simp only [squaredDistanceLimit, hg.dist_eq]

theorem tendsto_const_div_twice (a : ℝ) : Tendsto (fun t : ℝ≥0 => a / (2 * (t : ℝ))) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop (NNReal.tendsto_coe_atTop.2 tendsto_id |>.const_mul_atTop two_pos)

theorem squaredDistanceLimit_origin (γ : ℝ≥0 → X) : squaredDistanceLimit γ (γ 0) = 0 :=
  squaredDistanceLimit_eq_of_tendsto (tendsto_const_nhds.congr fun t => by rw [squaredDistanceQuotient, sub_self, zero_div])

theorem isGeodesicRay_const (p : X) : IsGeodesicRay (fun _ => p) 0 := fun _ _ => by rw [dist_self, zero_mul]

theorem squaredDistanceLimit_const (p n : X) : squaredDistanceLimit (fun _ => p) n = 0 :=
  squaredDistanceLimit_eq_of_tendsto ((tendsto_const_div_twice (-dist n p ^ 2)).congr fun t => by simp [squaredDistanceQuotient])

theorem IsGeodesicRay.dist_from_origin (h : IsGeodesicRay γ c) (t : ℝ≥0) : dist (γ 0) (γ t) = c * t := by
  rw [h, NNReal.coe_zero, zero_sub, abs_neg, abs_of_nonneg t.coe_nonneg]

variable [HadamardSpace X]

theorem IsGeodesicRay.point_on_segment (h : IsGeodesicRay γ c) {s t : ℝ≥0} (hst : s ≤ t) (ht : 0 < t) :
    γ s = geodesic (γ 0) (γ t) (s / t) := by
  have ht' : (0 : ℝ) < t := ht
  have hst' : (s : ℝ) ≤ t := hst
  have cn := cn_inequality (γ 0) (γ t) (γ s) (t := s / t) ⟨by positivity, (div_le_one ht').2 hst'⟩
  rw [dist_comm (γ s) (γ 0), h.dist_from_origin, h.dist_from_origin, h, abs_sub_comm, abs_of_nonneg (sub_nonneg.2 hst')] at cn
  have zero : (1 - (s : ℝ) / t) * (c * s) ^ 2 + s / t * (c * (t - s)) ^ 2 - s / t * (1 - s / t) * (c * t) ^ 2 = 0 := by
    field_simp
    ring
  rw [zero] at cn
  exact dist_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm cn (sq_nonneg _)))

theorem IsGeodesicRay.corrected_quotient_antitoneOn (h : IsGeodesicRay γ c) (n : X) :
    AntitoneOn (fun t : ℝ≥0 => squaredDistanceQuotient γ n t + dist n (γ 0) ^ 2 / (2 * t)) (Ioi 0) := by
  intro s hs t ht hst
  have hs' : (0 : ℝ) < s := mem_Ioi.mp hs
  have ht' : (0 : ℝ) < t := mem_Ioi.mp ht
  have hst' : (s : ℝ) ≤ t := hst
  have cn := cn_inequality (γ 0) (γ t) n (t := s / t) ⟨by positivity, (div_le_one ht').2 hst'⟩
  rw [← h.point_on_segment hst ht, h.dist_from_origin] at cn
  simp only [squaredDistanceQuotient, h.dist_from_origin, ← add_div]
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have key : (t : ℝ) * dist n (γ s) ^ 2 ≤
      (t - s) * dist n (γ 0) ^ 2 + s * dist n (γ t) ^ 2 - s * (t - s) * t * c ^ 2 := by
    refine (mul_le_mul_of_nonneg_left cn ht'.le).trans_eq ?_
    field_simp
  nlinarith

omit [HadamardSpace X] in
theorem IsGeodesicRay.corrected_quotient_lower_bound (h : IsGeodesicRay γ c) (n : X) {t : ℝ≥0} (ht : 0 < t) :
    -(c * dist n (γ 0)) ≤ squaredDistanceQuotient γ n t + dist n (γ 0) ^ 2 / (2 * t) := by
  have ht' : (0 : ℝ) < t := ht
  have hTriangle := dist_triangle n (γ 0) (γ t)
  rw [h.dist_from_origin] at hTriangle
  have sq := pow_le_pow_left₀ dist_nonneg hTriangle 2
  rw [squaredDistanceQuotient, h.dist_from_origin, ← add_div, le_div_iff₀ (by positivity)]
  nlinarith

-- Clamping t to at least 1 gives an antitone function on the whole domain.
theorem IsGeodesicRay.quotient_tendsto_and_bound (h : IsGeodesicRay γ c) (n : X) : Tendsto (squaredDistanceQuotient γ n) atTop (𝓝 (squaredDistanceLimit γ n)) ∧
    ∀ t, 0 < t → squaredDistanceLimit γ n ≤ squaredDistanceQuotient γ n t + dist n (γ 0) ^ 2 / (2 * t) := by
  set g := fun t : ℝ≥0 => squaredDistanceQuotient γ n t + dist n (γ 0) ^ 2 / (2 * t) with hg
  have anti : Antitone fun t : ℝ≥0 => g (max t 1) := fun s t hst =>
    h.corrected_quotient_antitoneOn n (mem_Ioi.mpr (lt_max_of_lt_right one_pos)) (mem_Ioi.mpr (lt_max_of_lt_right one_pos)) (max_le_max_right 1 hst)
  have bdd : BddBelow (range fun t : ℝ≥0 => g (max t 1)) :=
    ⟨_, by rintro _ ⟨t, rfl⟩; exact h.corrected_quotient_lower_bound n (lt_max_of_lt_right one_pos)⟩
  have lim : Tendsto g atTop (𝓝 (⨅ t, g (max t 1))) := by
    refine (tendsto_atTop_ciInf anti bdd).congr' ?_
    filter_upwards [eventually_ge_atTop 1] with t ht
    rw [max_eq_left ht]
  have lim' : Tendsto (squaredDistanceQuotient γ n) atTop (𝓝 (⨅ t, g (max t 1))) := by
    have := lim.sub (tendsto_const_div_twice (dist n (γ 0) ^ 2))
    rw [sub_zero] at this
    exact this.congr fun t => add_sub_cancel_right _ _
  rw [squaredDistanceLimit_eq_of_tendsto lim']
  refine ⟨lim', fun t ht => le_of_tendsto lim ?_⟩
  filter_upwards [eventually_ge_atTop t] with s hs
  exact h.corrected_quotient_antitoneOn n (mem_Ioi.mpr ht) (mem_Ioi.mpr (ht.trans_le hs)) hs

theorem IsGeodesicRay.tendsto_squaredDistanceQuotient (h : IsGeodesicRay γ c) (n : X) : Tendsto (squaredDistanceQuotient γ n) atTop (𝓝 (squaredDistanceLimit γ n)) :=
  (h.quotient_tendsto_and_bound n).1

theorem IsGeodesicRay.dist_sq_at_one_le (h : IsGeodesicRay γ c) (n : X) :
    dist n (γ 1) ^ 2 ≤ dist n (γ 0) ^ 2 + c ^ 2 - 2 * squaredDistanceLimit γ n := by
  have := (h.quotient_tendsto_and_bound n).2 1 one_pos
  rw [squaredDistanceQuotient, h.dist_from_origin, NNReal.coe_one] at this
  linarith

theorem IsGeodesicRay.limit_difference_sub_le (h : IsGeodesicRay γ c) (h' : IsGeodesicRay γ' c') {D : ℝ} (hD : ∀ t, dist (γ t) (γ' t) ≤ D * t)
    (n n' : X) : (squaredDistanceLimit γ n - squaredDistanceLimit γ' n) - (squaredDistanceLimit γ n' - squaredDistanceLimit γ' n') ≤ D * dist n n' := by
  refine le_of_tendsto (((h.tendsto_squaredDistanceQuotient n).sub (h'.tendsto_squaredDistanceQuotient n)).sub
    ((h.tendsto_squaredDistanceQuotient n').sub (h'.tendsto_squaredDistanceQuotient n'))) ?_
  filter_upwards [eventually_gt_atTop 0] with t ht
  have ht' : (0 : ℝ) < t := ht
  have q := reshetnyak_inequality n n' (γ t) (γ' t)
  have := mul_le_mul_of_nonneg_left (hD t) (dist_nonneg (x := n) (y := n'))
  simp only [squaredDistanceQuotient, ← sub_div]
  rw [div_le_iff₀ (by positivity)]
  nlinarith

-- Swap the test points to obtain the reverse bound.
theorem IsGeodesicRay.abs_limit_difference_sub_le (h : IsGeodesicRay γ c) (h' : IsGeodesicRay γ' c') {D : ℝ} (hD : ∀ t, dist (γ t) (γ' t) ≤ D * t)
    (n n' : X) : |(squaredDistanceLimit γ n - squaredDistanceLimit γ' n) - (squaredDistanceLimit γ n' - squaredDistanceLimit γ' n')| ≤ D * dist n n' := by
  have h₁ := h.limit_difference_sub_le h' hD n n'
  have h₂ := h.limit_difference_sub_le h' hD n' n
  rw [dist_comm n' n] at h₂
  exact abs_le.2 ⟨by linarith, h₁⟩

theorem IsGeodesicRay.abs_limit_sub_le (h : IsGeodesicRay γ c) (n n' : X) : |squaredDistanceLimit γ n - squaredDistanceLimit γ n'| ≤ c * dist n n' := by
  simpa only [squaredDistanceLimit_const, sub_zero] using h.abs_limit_difference_sub_le (isGeodesicRay_const (γ 0))
    (fun t => by rw [dist_comm, h.dist_from_origin]) n n'

theorem IsGeodesicRay.continuous_squaredDistanceLimit (h : IsGeodesicRay γ c) : Continuous (squaredDistanceLimit γ) :=
  (LipschitzWith.of_dist_le' (K := c) fun n n' => h.abs_limit_sub_le n n').continuous

theorem IsGeodesicRay.squaredDistanceLimit_reparam (h : IsGeodesicRay γ c) (ξ : ℝ≥0) (n : X) : squaredDistanceLimit (fun t => γ (t * ξ)) n = ξ * squaredDistanceLimit γ n := by
  rcases eq_zero_or_pos ξ with rfl | hξ
  · simp only [mul_zero, squaredDistanceLimit_const, NNReal.coe_zero, zero_mul]
  have hξReal : (0 : ℝ) < ξ := hξ
  have lim : Tendsto (fun t : ℝ≥0 => t * ξ) atTop atTop := by
    rw [← NNReal.tendsto_coe_atTop]
    simpa using (NNReal.tendsto_coe_atTop.2 tendsto_id).atTop_mul_const hξReal
  refine squaredDistanceLimit_eq_of_tendsto ((((h.tendsto_squaredDistanceQuotient n).comp lim).const_mul (ξ : ℝ)).congr fun t => ?_)
  simp only [squaredDistanceQuotient, Function.comp, zero_mul, NNReal.coe_mul]
  rcases eq_or_lt_of_le t.coe_nonneg with e | e
  · simp [← e]
  · field_simp

end HadamardSpace
end RationalAbcReading.Lifts
end

/-! ## Concavity in the spatial variable (P.M14695) -/

section
open Filter Topology Set
open scoped NNReal
namespace RationalAbcReading.Lifts
namespace HadamardSpace
variable {X : Type*} [MetricSpace X] {γ : ℝ≥0 → X} {c : ℝ}

variable [HadamardSpace X]

theorem geodesicallyConcave_squaredDistanceQuotient (γ : ℝ≥0 → X) (s : ℝ≥0) : GeodesicallyConcave fun n => squaredDistanceQuotient γ n s := by
  intro x y t ht
  have cn := cn_inequality x y (γ s) ht
  have drop : 0 ≤ t * (1 - t) * dist x y ^ 2 := mul_nonneg (mul_nonneg ht.1 (sub_nonneg.2 ht.2)) (sq_nonneg _)
  simp only [squaredDistanceQuotient, ← mul_div_assoc, ← add_div, dist_comm _ (γ s)]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  linarith

theorem IsGeodesicRay.concave_squaredDistanceLimit (h : IsGeodesicRay γ c) : GeodesicallyConcave (squaredDistanceLimit γ) := fun x y t ht =>
  le_of_tendsto_of_tendsto' (((h.tendsto_squaredDistanceQuotient x).const_mul _).add ((h.tendsto_squaredDistanceQuotient y).const_mul _))
    (h.tendsto_squaredDistanceQuotient _) fun s => geodesicallyConcave_squaredDistanceQuotient γ s x y t ht

end HadamardSpace
end RationalAbcReading.Lifts
end

/-! ## Comparing diagonals and edges (P.M58648) -/

section
namespace RationalAbcReading.Lifts
namespace HadamardSpace
variable {X : Type*} [MetricSpace X]

def cubeDiagonalSum {q : ℕ} (x : (Fin q → Bool) → X) : ℝ := ∑ s, dist (x s) (x fun i => !s i) ^ 2

def cubeEdgeSum {q : ℕ} (x : (Fin q → Bool) → X) : ℝ :=
  ∑ s, ∑ i, dist (x s) (x (Function.update s i (!s i))) ^ 2

def cubeFace {q : ℕ} (x : (Fin (q + 1) → Bool) → X) (b : Bool) (s : Fin q → Bool) : X := x (Fin.cons b s)

variable {q : ℕ}

theorem sum_split_first_bit (f : (Fin (q + 1) → Bool) → ℝ) :
    ∑ s, f s = ∑ s : Fin q → Bool, (f (Fin.cons true s) + f (Fin.cons false s)) := by
  rw [← (Fin.consEquiv fun _ => Bool).sum_comp, Fintype.sum_prod_type, Fintype.sum_bool, Finset.sum_add_distrib]
  rfl

theorem sum_flip_all_bits (f : (Fin q → Bool) → ℝ) : ∑ s : Fin q → Bool, f (fun i => !s i) = ∑ s, f s :=
  (Equiv.piCongrRight fun _ : Fin q => Equiv.boolNot).sum_comp f

theorem flip_cons (b : Bool) (s : Fin q → Bool) :
    (fun i => !(Fin.cons b s : Fin (q + 1) → Bool) i) = Fin.cons (!b) fun i => !s i := by
  funext i
  refine Fin.cases rfl (fun _ => rfl) i

theorem cubeDiagonalSum_eq (x : (Fin (q + 1) → Bool) → X) : cubeDiagonalSum x = ∑ s : Fin q → Bool,
    (dist (cubeFace x true s) (cubeFace x false fun i => !s i) ^ 2 +
      dist (cubeFace x false s) (cubeFace x true fun i => !s i) ^ 2) := by
  simp only [cubeDiagonalSum, sum_split_first_bit, flip_cons, cubeFace, Bool.not_true, Bool.not_false]

theorem cubeEdgeSum_succ (x : (Fin (q + 1) → Bool) → X) : cubeEdgeSum x = cubeEdgeSum (cubeFace x true) +
    cubeEdgeSum (cubeFace x false) + 2 * ∑ s, dist (cubeFace x true s) (cubeFace x false s) ^ 2 := by
  simp only [cubeEdgeSum, sum_split_first_bit, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, Fin.update_cons_zero,
    ← Fin.cons_update, cubeFace, Bool.not_true, Bool.not_false, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [dist_comm (x (Fin.cons false s)) (x (Fin.cons true s)), Finset.sum_add_distrib]
  ring

variable [HadamardSpace X]

-- Pair a vertex and its complement in each face to form a quadrilateral.
theorem cubeDiagonalSum_succ_le (x : (Fin (q + 1) → Bool) → X) : cubeDiagonalSum x ≤ cubeDiagonalSum (cubeFace x true) +
    cubeDiagonalSum (cubeFace x false) + 2 * ∑ s, dist (cubeFace x true s) (cubeFace x false s) ^ 2 := by
  have flip := sum_flip_all_bits fun s => dist (cubeFace x true s) (cubeFace x false s) ^ 2
  rw [cubeDiagonalSum_eq, two_mul]
  nth_rewrite 1 [← flip]
  simp only [cubeDiagonalSum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun s _ => ?_
  have four := quadrilateral_inequality (cubeFace x true s) (cubeFace x false s) (cubeFace x false fun i => !s i)
    (cubeFace x true fun i => !s i)
  rw [dist_comm (cubeFace x false fun i => !s i), dist_comm (cubeFace x true fun i => !s i) (cubeFace x true s)]
    at four
  linarith

theorem cubeDiagonalSum_le_cubeEdgeSum (x : (Fin q → Bool) → X) : cubeDiagonalSum x ≤ cubeEdgeSum x := by
  induction q with
  | zero =>
    have flip_empty (s : Fin 0 → Bool) : (fun i => !s i) = s := Subsingleton.elim _ _
    simp [cubeDiagonalSum, cubeEdgeSum, flip_empty]
  | succ q ih =>
    have step := cubeDiagonalSum_succ_le x
    rw [cubeEdgeSum_succ]
    linarith [ih (cubeFace x true), ih (cubeFace x false)]

end HadamardSpace
end RationalAbcReading.Lifts
end

/-! ## Estimates for the lift argument (P.M29940) -/

section
open Filter Topology
open scoped NNReal ENNReal BigOperators
namespace RationalAbcReading.Lifts
universe u

namespace HadamardSpace
variable {X : Type*} [MetricSpace X] [HadamardSpace X]

private theorem projection_sq_estimate {K : Set X} (h : ClosedConvex K) (u y : X) :
    dist u (metricProjection K y) ^ 2 ≤ dist u (metricProjection K u) ^ 2 + dist u y ^ 2 := by
  have four := quadrilateral_inequality u (metricProjection K u) (metricProjection K y) y
  have angle := (metricProjection_spec h y).2 _ (metricProjection_mem h u)
  rw [dist_comm (metricProjection K u) y, dist_comm (metricProjection K u) (metricProjection K y), dist_comm (metricProjection K y) y, dist_comm y u] at four
  linarith

theorem cube_inequality (q : ℕ) (x : (Fin q → Bool) → X) :
    ∑ s, dist (x s) (x fun i => !s i) ^ 2 ≤
      ∑ s, ∑ i, dist (x s) (x (Function.update s i (!s i))) ^ 2 := cubeDiagonalSum_le_cubeEdgeSum x

theorem inductiveMean_orbit_error_bound {G : Type} [Group G] [Fintype G] [MulAction G X] [IsIsometricSMul G X] (y : X) (n : ℕ) :
    (∑ g : Fin (n + 1) → G, dist (inductiveMean (fun k => if h : k < n + 1 then g ⟨k, h⟩ • y else y) n)
      (metricProjection (MulAction.fixedPoints G X) y) ^ 2) / (Fintype.card G : ℝ) ^ (n + 1)
      ≤ dist y (metricProjection (MulAction.fixedPoints G X) y) ^ 2 / (n + 1) := average_orbit_error_sq_le y n

-- Project first onto K T, then onto K S. This supplies a competitor in K (S ∩ T).
theorem projection_inter_sq_le {r : Type} [DecidableEq r] {K : Finset r → Set X} (h : ProjectionStableFamily K) (y : X) (S T : Finset r) :
    dist y (metricProjection (K (S ∩ T)) y) ^ 2 ≤ dist y (metricProjection (K S) y) ^ 2 + dist y (metricProjection (K T) y) ^ 2 := by
  have mem := h.metricProjection_mem S T _ (metricProjection_mem (h.cc T) y)
  exact (pow_le_pow_left₀ dist_nonneg (dist_metricProjection_le (h.cc _) y mem) 2).trans (projection_sq_estimate (h.cc S) y _)

theorem geodesicallyConcave_squaredDistanceLimit {γ : ℝ≥0 → X} {c : ℝ} (h : IsGeodesicRay γ c) : GeodesicallyConcave (squaredDistanceLimit γ) := h.concave_squaredDistanceLimit

theorem dist_metricProjection_sq_le {K : Set X} (h : ClosedConvex K) (u y : X) :
    dist u (metricProjection K y) ^ 2 ≤ dist u (metricProjection K u) ^ 2 + dist u y ^ 2 := projection_sq_estimate h u y

theorem dist_inductiveMean_le {x y : ℕ → X} {r : ℝ} (n : ℕ) (h : ∀ i ≤ n, dist (x i) (y i) ≤ r) :
    dist (inductiveMean x n) (inductiveMean y n) ≤ r := by
  induction n with
  | zero => exact h 0 le_rfl
  | succ n ih =>
    have hα := mean_weight_mem_unit_interval n
    have hPrevious := mul_le_mul_of_nonneg_left (ih fun i hi => h i (hi.trans n.le_succ)) (sub_nonneg.2 hα.2)
    have new := mul_le_mul_of_nonneg_left (h _ le_rfl) hα.1
    refine (dist_geodesic_le _ _ _ _ hα).trans ?_
    linarith

theorem inductiveMean_mem {K : Set X} (hK : GeodesicallyConvex K) {x : ℕ → X} (n : ℕ) (h : ∀ i ≤ n, x i ∈ K) :
    inductiveMean x n ∈ K := by
  induction n with
  | zero => exact h 0 le_rfl
  | succ n ih => exact hK _ (ih fun i hi => h i (hi.trans n.le_succ)) _ (h _ le_rfl) _ (mean_weight_mem_unit_interval n)

theorem isometry_inductiveMean {Y : Type*} [MetricSpace Y] [HadamardSpace Y] {f : X → Y} (hf : Isometry f) (x : ℕ → X) (n : ℕ) :
    f (inductiveMean x n) = inductiveMean (fun i => f (x i)) n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [inductiveMean_succ, inductiveMean_succ, isometry_map_geodesic hf _ _ (mean_weight_mem_unit_interval n), ih]

theorem inductiveMean_error_sq_le {x : ℕ → X} {p : X} {r : ℝ} (n : ℕ) (hr : ∀ i ≤ n, dist (x i) p ≤ r)
    (h : ∀ i < n, dist (inductiveMean x i) p ^ 2 + dist p (x (i + 1)) ^ 2 ≤ dist (inductiveMean x i) (x (i + 1)) ^ 2) :
    dist (inductiveMean x n) p ^ 2 ≤ r ^ 2 / (n + 1) := by
  induction n with
  | zero => simpa [inductiveMean] using pow_le_pow_left₀ dist_nonneg (hr 0 le_rfl) 2
  | succ n ih =>
    refine reciprocal_bound_step n (ih (fun i hi => hr i (hi.trans n.le_succ)) fun i hi => h i (hi.trans n.lt_succ_self)) ?_
    refine (dist_geodesic_sq_le_of_pythagorean (mean_weight_mem_unit_interval n) (h n n.lt_succ_self)).trans ?_
    gcongr
    exact hr _ le_rfl
end HadamardSpace

end RationalAbcReading.Lifts
end

end
