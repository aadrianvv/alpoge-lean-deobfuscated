import RationalAbc.Lifts.GeodesicInequalities
import Mathlib.Analysis.Normed.Lp.PiLp

/-!
# Products, projections and barycenters in Hadamard spaces

Project 11 treats finite ℓ² products by summing squared distances.
Dilation of a metric by c > 0 multiplies squared distances by c².
The bi-Lipschitz identity transfers completeness. Geodesics in the
product are coordinatewise and rescaling preserves the parametrization.

The minimization argument uses the geodesic convexity inequality
with correction term t(1 − t) d(x,y)². Any two points with values
within ε² of a common lower bound lie within 2ε of each other.
For a nonnegative function with closed sublevel sets, a minimizing
sequence on a nonempty closed convex set therefore converges to a
minimizer. Along each segment starting there, letting t decrease to
zero gives quadratic growth away from the minimizer.

Apply this to squared distance to a point to obtain its metric
projection. A nonnegative weighted sum of squared distances with
total weight one gives the barycenter and its variance inequality.
Both choices are total. Their specifications require the indicated
closed convex set or weight conditions. The theorem at the end
relates the projection choice here to the one in `Projection`.
-/

noncomputable section

/-! ## Uniqueness via the squared-distance bound (P.M08834) -/

section
open Filter Topology
open scoped NNReal ENNReal BigOperators
namespace RationalAbcReading.Lifts.SegmentUniqueness
open HadamardSpace

theorem eq_geodesic_of_cn {X : Type*} [MetricSpace X] [HadamardSpace X] {x y p : X} {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1)
    (h : ∀ z, dist z p ^ 2 ≤ (1 - t) * dist z x ^ 2 + t * dist z y ^ 2 - t * (1 - t) * dist x y ^ 2) :
    p = geodesic x y t := by
  have ht' : 0 ≤ 1 - t := sub_nonneg.2 ht.2
  refine eq_geodesic_of_dist_le ht (abs_le_of_sq_le_sq' ?_ (mul_nonneg ht.1 dist_nonneg)).2
    (abs_le_of_sq_le_sq' ?_ (mul_nonneg ht' dist_nonneg)).2
  · have hx := h x
    rw [dist_self] at hx
    exact hx.trans_eq (by ring)
  · have hy := h y
    rw [dist_self, dist_comm y p, dist_comm y x] at hy
    exact hy.trans_eq (by ring)

end RationalAbcReading.Lifts.SegmentUniqueness
end

/-! ## Finite products and positive rescaling (P.M44549) -/

section
open Filter Topology
open scoped NNReal ENNReal BigOperators
namespace RationalAbcReading.Lifts
universe u

private theorem piLp_dist_sq {ι : Type*} [Fintype ι] {X : ι → Type*} [∀ i, MetricSpace (X i)] (p q : PiLp 2 X) :
    dist p q ^ 2 = ∑ i, dist (p.ofLp i) (q.ofLp i) ^ 2 := by
  rw [PiLp.dist_eq_sum (by norm_num), ENNReal.toReal_ofNat, ← Real.sqrt_eq_rpow]
  simp only [Real.rpow_two]
  exact Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)

instance instHadamardPiLp {ι : Type*} [Fintype ι] {X : ι → Type*} [∀ i, MetricSpace (X i)] [∀ i, HadamardSpace (X i)] :
    HadamardSpace (PiLp 2 X) where
  exists_midpoint p q := by
    choose m hm using fun i => HadamardSpace.exists_midpoint (p.ofLp i) (q.ofLp i)
    refine ⟨WithLp.toLp 2 m, fun z => ?_⟩
    simp only [piLp_dist_sq, Finset.sum_div, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_le_sum fun i _ => hm i (z.ofLp i)

def RescaledMetric (_c : {c : ℝ // 0 < c}) (X : Type*) := X

instance instMetricRescaled (c : {c : ℝ // 0 < c}) (X : Type*) [MetricSpace X] : MetricSpace (RescaledMetric c X) where
  dist x y := c.1 * dist (show X from x) (show X from y)
  dist_self x := by rw [dist_self (α := X), mul_zero]
  dist_comm x y := by rw [dist_comm]
  dist_triangle x y z := by
    rw [← mul_add]; exact mul_le_mul_of_nonneg_left (dist_triangle (α := X) x y z) c.2.le
  eq_of_dist_eq_zero h := eq_of_dist_eq_zero (γ := X) ((mul_eq_zero.1 h).resolve_left c.2.ne')

instance instHadamardRescaled (c : {c : ℝ // 0 < c}) (X : Type*) [MetricSpace X] [HadamardSpace X] : HadamardSpace (RescaledMetric c X) := by
  have hd : ∀ x y : X, dist (α := RescaledMetric c X) x y = c.1 * dist x y := fun _ _ => rfl
  let e : X → RescaledMetric c X := id
  have hlip : LipschitzWith ⟨c.1, c.2.le⟩ e := LipschitzWith.of_dist_le_mul fun x y => (hd x y).le
  have hanti : AntilipschitzWith ⟨c.1⁻¹, inv_nonneg.2 c.2.le⟩ e :=
    AntilipschitzWith.of_le_mul_dist fun x y => (inv_mul_cancel_left₀ c.2.ne' (dist x y)).ge
  have : CompleteSpace (RescaledMetric c X) :=
    ((hanti.isUniformInducing hlip.uniformContinuous).completeSpace_congr Function.surjective_id).1 inferInstance
  refine ⟨fun x y => ?_⟩
  obtain ⟨m, hm⟩ := HadamardSpace.exists_midpoint (X := X) x y
  refine ⟨m, fun (z : X) => ?_⟩
  change (c.1 * dist (α := X) z m) ^ 2 ≤ ((c.1 * dist (α := X) z x) ^ 2 + (c.1 * dist (α := X) z y) ^ 2) / 2 -
    (c.1 * dist (α := X) x y) ^ 2 / 4
  nlinarith [mul_le_mul_of_nonneg_left (hm z) (sq_nonneg c.1)]
namespace HadamardSpace

theorem piLp_geodesic_apply {ι : Type*} [Fintype ι] {X : ι → Type*} [∀ i, MetricSpace (X i)] [∀ i, HadamardSpace (X i)]
    (x y : PiLp 2 X) {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) (i : ι) :
    (geodesic x y t).ofLp i = geodesic (x.ofLp i) (y.ofLp i) t := by
  rw [← SegmentUniqueness.eq_geodesic_of_cn (p := WithLp.toLp 2 fun i => geodesic (x.ofLp i) (y.ofLp i) t) ht fun z => ?_]
  simp only [piLp_dist_sq, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  exact Finset.sum_le_sum fun i _ => cn_inequality (x.ofLp i) (y.ofLp i) (z.ofLp i) ht

theorem rescaled_geodesic (c : {c : ℝ // 0 < c}) {X : Type*} [MetricSpace X] [HadamardSpace X] (x y : X) {t : ℝ}
    (ht : t ∈ Set.Icc (0:ℝ) 1) : geodesic (X := RescaledMetric c X) x y t = geodesic (X := X) x y t := by
  refine (SegmentUniqueness.eq_geodesic_of_cn (X := RescaledMetric c X) ht fun (z : X) => ?_).symm
  change (c.1 * dist z (geodesic x y t)) ^ 2 ≤
    (1 - t) * (c.1 * dist z x) ^ 2 + t * (c.1 * dist z y) ^ 2 - t * (1 - t) * (c.1 * dist x y) ^ 2
  nlinarith [mul_le_mul_of_nonneg_left (cn_inequality (X := X) x y z ht) (sq_nonneg c.1)]
end HadamardSpace

end RationalAbcReading.Lifts
end

/-! ## Minimizing strongly convex functions (P.M17783) -/

section
open Filter Topology
open scoped BigOperators
namespace RationalAbcReading.Lifts.HadamardSpace.ProjectionProof
variable {X : Type*} [MetricSpace X] [HadamardSpace X]

def StronglyGeodesicallyConvex (f : X → ℝ) : Prop := ∀ x y, ∀ t ∈ Set.Icc (0:ℝ) 1,
  f (geodesic x y t) ≤ (1 - t) * f x + t * f y - t * (1 - t) * dist x y ^ 2

private theorem le_of_forall_positive_parameters {a b D : ℝ} (h : ∀ t ∈ Set.Ioc (0:ℝ) 1, a + (1 - t) * D ≤ b) : a + D ≤ b := by
  have hc : Continuous fun t : ℝ => a + (1 - t) * D := by fun_prop
  have ht : Tendsto (fun t : ℝ => a + (1 - t) * D) (𝓝[>] 0) (𝓝 (a + (1 - 0) * D)) :=
    (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  have := le_of_tendsto ht (mem_of_superset (Ioc_mem_nhdsGT zero_lt_one) h)
  simpa using this

theorem StronglyGeodesicallyConvex.quadratic_growth {K : Set X} (hK : GeodesicallyConvex K) {f : X → ℝ} (hf : StronglyGeodesicallyConvex f) {p : X} (hp : p ∈ K)
    (hmin : ∀ y ∈ K, f p ≤ f y) {y : X} (hy : y ∈ K) : f p + dist p y ^ 2 ≤ f y := by
  refine le_of_forall_positive_parameters fun t ht => ?_
  have ht' : t ∈ Set.Icc (0:ℝ) 1 := ⟨ht.1.le, ht.2⟩
  have h := (hmin _ (hK p hp y hy t ht')).trans (hf p y t ht')
  refine le_of_mul_le_mul_left ?_ ht.1
  linarith

theorem StronglyGeodesicallyConvex.near_minimizer_dist_le {K : Set X} (hK : GeodesicallyConvex K) {f : X → ℝ} (hf : StronglyGeodesicallyConvex f) {m ε : ℝ} (hε : 0 ≤ ε)
    (hm : ∀ y ∈ K, m ≤ f y) {y z : X} (hy : y ∈ K) (hz : z ∈ K) (hfy : f y ≤ m + ε ^ 2) (hfz : f z ≤ m + ε ^ 2) :
    dist y z ≤ 2 * ε := by
  have ht : (1 / 2 : ℝ) ∈ Set.Icc (0:ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have h := (hm _ (hK y hy z hz _ ht)).trans (hf y z _ ht)
  refine (pow_le_pow_iff_left₀ dist_nonneg (by positivity) two_ne_zero).1 ?_
  linarith

-- Choose points at height at most 1 / (n + 1)² above the infimum.
theorem StronglyGeodesicallyConvex.exists_minimizer {K : Set X} (hK : ClosedConvex K) {f : X → ℝ} (hf : StronglyGeodesicallyConvex f)
    (hl : ∀ c, IsClosed {y | f y ≤ c}) (h0 : ∀ y, 0 ≤ f y) : ∃ p ∈ K, ∀ y ∈ K, f p ≤ f y := by
  have hb : BddBelow (f '' K) := ⟨0, by rintro _ ⟨y, -, rfl⟩; exact h0 y⟩
  set m := sInf (f '' K) with hmDef
  have hm : ∀ y ∈ K, m ≤ f y := fun y hy => csInf_le hb ⟨y, hy, rfl⟩
  set ε : ℕ → ℝ := fun n => 1 / ((n:ℝ) + 1) with hεDef
  have hε0 : ∀ n, 0 < ε n := fun n => Nat.one_div_pos_of_nat
  have hεLimit : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hεAnti : ∀ {N n : ℕ}, N ≤ n → ε n ^ 2 ≤ ε N ^ 2 := fun h =>
    pow_le_pow_left₀ (hε0 _).le (Nat.one_div_le_one_div h) 2
  have hex : ∀ n, ∃ y ∈ K, f y ≤ m + ε n ^ 2 := fun n => by
    have hlt : sInf (f '' K) < m + ε n ^ 2 := lt_add_of_pos_right m (pow_pos (hε0 n) 2)
    obtain ⟨_, ⟨y, hy, rfl⟩, hlt⟩ := exists_lt_of_csInf_lt (hK.nonempty.image f) hlt
    exact ⟨y, hy, hlt.le⟩
  choose u huMem hu using hex
  have huBound : ∀ {N n : ℕ}, N ≤ n → f (u n) ≤ m + ε N ^ 2 := fun h => (hu _).trans (by linarith [hεAnti h])
  have huCauchy : CauchySeq u := by
    refine cauchySeq_of_le_tendsto_0 (fun N => 2 * ε N) (fun n k N hn hk => ?_) (by simpa using hεLimit.const_mul 2)
    exact hf.near_minimizer_dist_le hK.convex (hε0 N).le hm (huMem n) (huMem k) (huBound hn) (huBound hk)
  obtain ⟨p, hp⟩ := cauchySeq_tendsto_of_complete huCauchy
  refine ⟨p, hK.closed.mem_of_tendsto hp (.of_forall huMem), fun y hy => le_trans ?_ (hm y hy)⟩
  have hN : ∀ N, f p ≤ m + ε N ^ 2 := fun N =>
    (hl _).mem_of_tendsto hp (eventually_atTop.2 ⟨N, fun n hn => huBound hn⟩)
  have ht : Tendsto (fun N => m + ε N ^ 2) atTop (𝓝 (m + 0 ^ 2)) := (hεLimit.pow 2).const_add m
  simpa using ge_of_tendsto' ht hN

theorem StronglyGeodesicallyConvex.exists_minimizer_with_growth {K : Set X} (hK : ClosedConvex K) {f : X → ℝ} (hf : StronglyGeodesicallyConvex f)
    (hl : ∀ c, IsClosed {y | f y ≤ c}) (h0 : ∀ y, 0 ≤ f y) : ∃ p ∈ K, ∀ y ∈ K, f p + dist p y ^ 2 ≤ f y := by
  obtain ⟨p, hp, hmin⟩ := hf.exists_minimizer hK hl h0
  exact ⟨p, hp, fun y hy => hf.quadratic_growth hK.convex hp hmin hy⟩

theorem projection_witness (K : Set X) (x : X) : ∃ p : X, ClosedConvex K →
    p ∈ K ∧ ∀ y ∈ K, dist x p ^ 2 + dist p y ^ 2 ≤ dist x y ^ 2 := by
  by_cases hK : ClosedConvex K
  · have hf : StronglyGeodesicallyConvex fun y => dist x y ^ 2 := fun y z t ht => cn_inequality y z x ht
    obtain ⟨p, hp, h⟩ := hf.exists_minimizer_with_growth hK (fun c => isClosed_le (by fun_prop) continuous_const)
      fun y => by positivity
    exact ⟨p, fun _ => ⟨hp, h⟩⟩
  · exact ⟨x, fun h => absurd h hK⟩
-- The weights sum to one, so the full strong convexity correction survives.
theorem convexity_of_weighted_squared_dist {ι : Type*} (s : Finset ι) (w : ι → ℝ) (x : ι → X) (h0 : ∀ i ∈ s, 0 ≤ w i)
    (h1 : ∑ i ∈ s, w i = 1) : StronglyGeodesicallyConvex fun z => ∑ i ∈ s, w i * dist z (x i) ^ 2 := by
  intro y z t ht
  have hle : ∑ i ∈ s, w i * dist (geodesic y z t) (x i) ^ 2 ≤ ∑ i ∈ s, ((1 - t) * (w i * dist y (x i) ^ 2) +
      t * (w i * dist z (x i) ^ 2) - t * (1 - t) * dist y z ^ 2 * w i) := by
    refine Finset.sum_le_sum fun i hi => ?_
    have h := mul_le_mul_of_nonneg_left (cn_inequality y z (x i) ht) (h0 i hi)
    rw [dist_comm (x i), dist_comm (x i), dist_comm (x i)] at h
    linarith
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum,
    h1, mul_one] at hle
  exact hle

theorem barycenter_witness {ι : Type*} (s : Finset ι) (w : ι → ℝ) (x : ι → X) [Nonempty X] : ∃ b : X,
    (∀ i ∈ s, 0 ≤ w i) → ∑ i ∈ s, w i = 1 → ∀ z,
      dist z b ^ 2 + ∑ i ∈ s, w i * dist b (x i) ^ 2 ≤ ∑ i ∈ s, w i * dist z (x i) ^ 2 := by
  by_cases h : (∀ i ∈ s, 0 ≤ w i) ∧ ∑ i ∈ s, w i = 1
  · obtain ⟨b, -, hb⟩ := (convexity_of_weighted_squared_dist s w x h.1 h.2).exists_minimizer_with_growth ClosedConvex.univ
      (fun c => isClosed_le (by fun_prop) continuous_const)
      fun y => Finset.sum_nonneg fun i hi => mul_nonneg (h.1 i hi) (sq_nonneg _)
    refine ⟨b, fun _ _ z => ?_⟩
    have := hb z trivial
    rw [dist_comm z b]
    linarith
  · exact ⟨Classical.arbitrary X, fun h0 h1 => absurd ⟨h0, h1⟩ h⟩

end RationalAbcReading.Lifts.HadamardSpace.ProjectionProof
end

/-! ## Choices of projection and barycenter (P.M53316) -/

section
open Filter Topology
open scoped NNReal ENNReal BigOperators
namespace RationalAbcReading.Lifts
universe u

namespace HadamardSpace
variable {X : Type*} [MetricSpace X] [HadamardSpace X]

theorem exists_metricProjection (K : Set X) (x : X) : ∃ p : X, ClosedConvex K →
    p ∈ K ∧ ∀ y ∈ K, dist x p ^ 2 + dist p y ^ 2 ≤ dist x y ^ 2 := ProjectionProof.projection_witness K x

def metricProjection (K : Set X) (x : X) : X := (exists_metricProjection K x).choose

theorem exists_barycenter {ι : Type*} (s : Finset ι) (w : ι → ℝ) (x : ι → X) [Nonempty X] : ∃ b : X,
    (∀ i ∈ s, 0 ≤ w i) → ∑ i ∈ s, w i = 1 → ∀ z,
      dist z b ^ 2 + ∑ i ∈ s, w i * dist b (x i) ^ 2 ≤ ∑ i ∈ s, w i * dist z (x i) ^ 2 := ProjectionProof.barycenter_witness s w x

def barycenter {ι : Type*} (s : Finset ι) (w : ι → ℝ) (x : ι → X) [Nonempty X] : X :=
  (exists_barycenter s w x).choose
/-- A family of nonempty closed convex sets preserving intersections.
Projection onto K S sends each K T into K (S ∩ T). -/
structure ProjectionStableFamily {r : Type} [DecidableEq r] (K : Finset r → Set X) : Prop where
  cc : ∀ S, ClosedConvex (K S)
  inter : ∀ S T, K S ∩ K T = K (S ∩ T)
  metricProjection_mem : ∀ S T, ∀ y ∈ K T, metricProjection (K S) y ∈ K (S ∩ T)
end HadamardSpace

end RationalAbcReading.Lifts
end

/-! ## Projection and limits of nested families (P.M89110) -/

section
open Filter Topology
open scoped BigOperators
namespace RationalAbcReading.Lifts.HadamardSpace.ProjectionProof
variable {X : Type*} [MetricSpace X] [HadamardSpace X]

theorem metricProjection_spec {K : Set X} (h : ClosedConvex K) (x : X) :
    metricProjection K x ∈ K ∧ ∀ y ∈ K, dist x (metricProjection K x) ^ 2 + dist (metricProjection K x) y ^ 2 ≤ dist x y ^ 2 :=
  (exists_metricProjection K x).choose_spec h

theorem metricProjection_mem {K : Set X} (h : ClosedConvex K) (x : X) : metricProjection K x ∈ K := (metricProjection_spec h x).1

theorem dist_metricProjection_le {K : Set X} (h : ClosedConvex K) (x : X) {y : X} (hy : y ∈ K) : dist x (metricProjection K x) ≤ dist x y := by
  refine (pow_le_pow_iff_left₀ dist_nonneg dist_nonneg two_ne_zero).1 ?_
  linarith [(metricProjection_spec h x).2 y hy, sq_nonneg (dist (metricProjection K x) y)]

omit [HadamardSpace X] in
theorem eq_of_dist_sq_nonpos {x y : X} (h : dist x y ^ 2 ≤ 0) : x = y :=
  eq_of_dist_eq_zero (pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm h (sq_nonneg _)))

theorem eq_metricProjection_of_dist_le {K : Set X} (h : ClosedConvex K) {x p : X} (hp : p ∈ K) (hd : dist x p ≤ dist x (metricProjection K x)) :
    p = metricProjection K x := by
  refine (eq_of_dist_sq_nonpos ?_).symm
  linarith [(metricProjection_spec h x).2 p hp, pow_le_pow_left₀ dist_nonneg hd 2]

theorem metricProjection_of_mem {K : Set X} (h : ClosedConvex K) {x : X} (hx : x ∈ K) : metricProjection K x = x :=
  (eq_metricProjection_of_dist_le h hx (by rw [dist_self]; exact dist_nonneg)).symm
-- Restrict to the smaller set when the original projection already lies in it.
theorem metricProjection_of_subset {K K' : Set X} (h : ClosedConvex K) (h' : ClosedConvex K') (hs : K ⊆ K') {x : X}
    (hx : metricProjection K' x ∈ K) : metricProjection K x = metricProjection K' x :=
  (eq_metricProjection_of_dist_le h hx (dist_metricProjection_le h' x (hs (metricProjection_mem h x)))).symm

theorem closedConvex_image {Y : Type*} [MetricSpace Y] [HadamardSpace Y] {f : X → Y} (hf : Isometry f) {K : Set X}
    (h : ClosedConvex K) : ClosedConvex (f '' K) := by
  refine ⟨hf.isClosedEmbedding.isClosedMap K h.closed, ?_, h.nonempty.image f⟩
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ t ht
  exact ⟨geodesic x y t, h.convex x hx y hy t ht, isometry_map_geodesic hf x y ht⟩

theorem isometry_metricProjection {Y : Type*} [MetricSpace Y] [HadamardSpace Y] {f : X → Y} (hf : Isometry f) {K : Set X}
    (h : ClosedConvex K) (x : X) : f (metricProjection K x) = metricProjection (f '' K) (f x) := by
  have h' := closedConvex_image hf h
  refine eq_metricProjection_of_dist_le h' ⟨_, metricProjection_mem h x, rfl⟩ ?_
  obtain ⟨y, hy, hy'⟩ := metricProjection_mem h' (f x)
  rw [← hy', hf.dist_eq, hf.dist_eq]
  exact dist_metricProjection_le h x hy

theorem le_of_twice_sq_le {d r : ℝ} (hr : 0 ≤ r) (h : 2 * d ^ 2 ≤ 2 * d * r) : d ≤ r := by
  by_contra hlt
  have hlt := not_le.1 hlt
  nlinarith

theorem metricProjection_lipschitz {K : Set X} (h : ClosedConvex K) : LipschitzWith 1 (metricProjection K) := by
  refine LipschitzWith.mk_one fun x y => le_of_twice_sq_le dist_nonneg ?_
  have h₁ := (metricProjection_spec h x).2 _ (metricProjection_mem h y)
  have h₂ := (metricProjection_spec h y).2 _ (metricProjection_mem h x)
  have h₃ := reshetnyak_inequality x y (metricProjection K x) (metricProjection K y)
  rw [dist_comm (metricProjection K y) (metricProjection K x)] at h₂
  linarith

section Limits
variable {ι : Type*} [SemilatticeSup ι] [Nonempty ι]

theorem exists_limit_of_sq_dist_control {p : ι → X} {a : ι → ℝ} {l : ℝ} (ha : Tendsto a atTop (𝓝 l))
    (h : ∀ N n, N ≤ n → dist (p n) (p N) ^ 2 ≤ |a n - a N|) : ∃ q, Tendsto p atTop (𝓝 q) := by
  refine cauchySeq_tendsto_of_complete (Metric.cauchySeq_iff'.2 fun ε hε => ?_)
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff'.1 ha.cauchySeq (ε ^ 2) (by positivity)
  refine ⟨N, fun n hn => (pow_lt_pow_iff_left₀ dist_nonneg hε.le two_ne_zero).1 ?_⟩
  exact (h N n hn).trans_lt (by simpa [Real.dist_eq] using hN n hn)

theorem exists_limit_of_bounded_projections {K : ι → Set X} (h : ∀ n, ClosedConvex (K n)) (hK : Antitone K) {x : X} {r : ℝ}
    (hr : ∀ n, dist x (metricProjection (K n) x) ≤ r) :
    ∃ q ∈ ⋂ n, K n, dist x q ≤ r ∧ Tendsto (fun n => metricProjection (K n) x) atTop (𝓝 q) := by
  have hspec : ∀ N n, N ≤ n → dist x (metricProjection (K N) x) ^ 2 + dist (metricProjection (K N) x) (metricProjection (K n) x) ^ 2 ≤
      dist x (metricProjection (K n) x) ^ 2 := fun N n hn => (metricProjection_spec (h N) x).2 _ (hK hn (metricProjection_mem (h n) x))
  have hmono : Monotone fun n => dist x (metricProjection (K n) x) ^ 2 := fun N n hn =>
    le_trans (le_add_of_nonneg_right (sq_nonneg _)) (hspec N n hn)
  have hbdd : BddAbove (Set.range fun n => dist x (metricProjection (K n) x) ^ 2) :=
    ⟨r ^ 2, by rintro _ ⟨n, rfl⟩; exact pow_le_pow_left₀ dist_nonneg (hr n) 2⟩
  obtain ⟨q, hq⟩ := exists_limit_of_sq_dist_control (p := fun n => metricProjection (K n) x) (tendsto_atTop_ciSup hmono hbdd)
    fun N n hn => le_trans (by rw [dist_comm]; linarith [hspec N n hn]) (le_abs_self _)
  refine ⟨q, Set.mem_iInter.2 fun N => ?_, le_of_tendsto' (tendsto_const_nhds.dist hq) hr, hq⟩
  exact (h N).closed.mem_of_tendsto hq (eventually_atTop.2 ⟨N, fun n hn => hK hn (metricProjection_mem (h n) x)⟩)

theorem tendsto_projection_iInter {K : ι → Set X} (h : ∀ n, ClosedConvex (K n)) (hK : Antitone K)
    (ne : (⋂ n, K n).Nonempty) (x : X) :
    Tendsto (fun n => metricProjection (K n) x) atTop (𝓝 (metricProjection (⋂ n, K n) x)) := by
  have hc := ClosedConvex.iInter h ne
  obtain ⟨q, hq, hd, ht⟩ := exists_limit_of_bounded_projections h hK (x := x) (r := dist x (metricProjection (⋂ n, K n) x))
    fun n => dist_metricProjection_le (h n) x (Set.mem_iInter.1 (metricProjection_mem hc x) n)
  rwa [← eq_metricProjection_of_dist_le hc hq hd]

theorem closedConvex_closure_iUnion {K : ι → Set X} (h : ∀ n, ClosedConvex (K n)) (hK : Monotone K) :
    ClosedConvex (closure (⋃ n, K n)) := by
  refine ⟨isClosed_closure, GeodesicallyConvex.closure fun y hy z hz t ht => ?_, Set.Nonempty.closure ?_⟩
  · obtain ⟨n, hn⟩ := Set.mem_iUnion.1 hy
    obtain ⟨k, hk⟩ := Set.mem_iUnion.1 hz
    exact Set.mem_iUnion.2 ⟨n ⊔ k, (h _).convex y (hK le_sup_left hn) z (hK le_sup_right hk) t ht⟩
  · obtain ⟨n⟩ := ‹Nonempty ι›
    exact (h n).nonempty.mono (Set.subset_iUnion K n)

theorem tendsto_projection_closure_iUnion {K : ι → Set X} (h : ∀ n, ClosedConvex (K n)) (hK : Monotone K) (x : X) :
    Tendsto (fun n => metricProjection (K n) x) atTop (𝓝 (metricProjection (closure (⋃ n, K n)) x)) := by
  have hc := closedConvex_closure_iUnion h hK
  have hspec : ∀ N n, N ≤ n → dist x (metricProjection (K n) x) ^ 2 + dist (metricProjection (K n) x) (metricProjection (K N) x) ^ 2 ≤
      dist x (metricProjection (K N) x) ^ 2 := fun N n hn => (metricProjection_spec (h n) x).2 _ (hK hn (metricProjection_mem (h N) x))
  have hanti : Antitone fun n => dist x (metricProjection (K n) x) ^ 2 := fun N n hn =>
    le_trans (le_add_of_nonneg_right (sq_nonneg _)) (hspec N n hn)
  have hbdd : BddBelow (Set.range fun n => dist x (metricProjection (K n) x) ^ 2) :=
    ⟨0, by rintro _ ⟨n, rfl⟩; exact sq_nonneg _⟩
  obtain ⟨q, hq⟩ := exists_limit_of_sq_dist_control (p := fun n => metricProjection (K n) x) (tendsto_atTop_ciInf hanti hbdd)
    fun N n hn => le_trans (by linarith [hspec N n hn]) (neg_le_abs _)
  have hqMem : q ∈ closure (⋃ n, K n) :=
    mem_closure_of_tendsto hq (.of_forall fun n => Set.mem_iUnion.2 ⟨n, metricProjection_mem (h n) x⟩)
  have hUnion : (⋃ n, K n) ⊆ {y | dist x q ≤ dist x y} := fun y hy => by
    obtain ⟨N, hN⟩ := Set.mem_iUnion.1 hy
    exact le_of_tendsto (tendsto_const_nhds.dist hq)
      (eventually_atTop.2 ⟨N, fun n hn => dist_metricProjection_le (h n) x (hK hn hN)⟩)
  have hClosed : IsClosed {y | dist x q ≤ dist x y} := isClosed_le continuous_const (by fun_prop)
  rwa [← eq_metricProjection_of_dist_le hc hqMem (closure_minimal hUnion hClosed (metricProjection_mem hc x))]

end Limits

end RationalAbcReading.Lifts.HadamardSpace.ProjectionProof
end

/-! ## Variance and stability of barycenters (P.M09709) -/

section
open Filter Topology
open scoped BigOperators
namespace RationalAbcReading.Lifts.HadamardSpace.ProjectionProof
variable {X : Type*} [MetricSpace X] [HadamardSpace X]

section Barycenters
variable [Nonempty X] {ι : Type*} (s : Finset ι) (w : ι → ℝ) (x : ι → X) (h0 : ∀ i ∈ s, 0 ≤ w i)
  (h1 : ∑ i ∈ s, w i = 1)
include h0 h1

theorem variance_inequality (z : X) : dist z (barycenter s w x) ^ 2 + ∑ i ∈ s, w i * dist (barycenter s w x) (x i) ^ 2 ≤
    ∑ i ∈ s, w i * dist z (x i) ^ 2 := (exists_barycenter s w x).choose_spec h0 h1 z

theorem barycenter_minimal (z : X) : ∑ i ∈ s, w i * dist (barycenter s w x) (x i) ^ 2 ≤ ∑ i ∈ s, w i * dist z (x i) ^ 2 :=
  le_trans (le_add_of_nonneg_left (sq_nonneg _)) (variance_inequality s w x h0 h1 z)

theorem eq_barycenter_of_minimal {b : X}
    (h : ∑ i ∈ s, w i * dist b (x i) ^ 2 ≤ ∑ i ∈ s, w i * dist (barycenter s w x) (x i) ^ 2) : b = barycenter s w x :=
  eq_of_dist_sq_nonpos (by linarith [variance_inequality s w x h0 h1 b])

theorem barycenter_mem {K : Set X} (hK : ClosedConvex K) (hx : ∀ i ∈ s, x i ∈ K) : barycenter s w x ∈ K := by
  have h : metricProjection K (barycenter s w x) = barycenter s w x := by
    refine eq_barycenter_of_minimal s w x h0 h1 (Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left ?_ (h0 i hi))
    exact le_trans (le_add_of_nonneg_left (sq_nonneg _)) ((metricProjection_spec hK (barycenter s w x)).2 _ (hx i hi))
  rw [← h]
  exact metricProjection_mem hK _

theorem isometry_barycenter {Y : Type*} [MetricSpace Y] [HadamardSpace Y] [Nonempty Y] {f : X → Y} (hf : Isometry f) :
    f (barycenter s w x) = barycenter s w fun i => f (x i) := by
  obtain ⟨b, hb⟩ := barycenter_mem s w (fun i => f (x i)) h0 h1 (closedConvex_range hf) fun i _ => ⟨x i, rfl⟩
  refine eq_barycenter_of_minimal s w (fun i => f (x i)) h0 h1 ?_
  rw [← hb]
  simp only [hf.dist_eq]
  exact barycenter_minimal s w x h0 h1 b

-- Apply Reshetnyak to each pair and sum with the common weights.
theorem dist_barycenter_le (y : ι → X) : dist (barycenter s w x) (barycenter s w y) ≤ ∑ i ∈ s, w i * dist (x i) (y i) := by
  set b := barycenter s w x with hb
  set c := barycenter s w y with hc
  refine le_of_twice_sq_le (Finset.sum_nonneg fun i hi => mul_nonneg (h0 i hi) dist_nonneg) ?_
  have h₁ := variance_inequality s w x h0 h1 c
  have h₂ := variance_inequality s w y h0 h1 b
  rw [← hb, dist_comm c b] at h₁
  rw [← hc] at h₂
  have h₃ : ∑ i ∈ s, (w i * dist b (y i) ^ 2 + w i * dist c (x i) ^ 2 - w i * dist b (x i) ^ 2 -
      w i * dist c (y i) ^ 2) ≤ ∑ i ∈ s, 2 * dist b c * (w i * dist (x i) (y i)) :=
    Finset.sum_le_sum fun i hi => by linarith [mul_le_mul_of_nonneg_left (reshetnyak_inequality b c (x i) (y i)) (h0 i hi)]
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum] at h₃
  linarith

theorem barycenter_reindex {κ : Type*} (t : Finset κ) (e : κ ≃ ι) (he : ∀ k, k ∈ t ↔ e k ∈ s) :
    barycenter t (fun k => w (e k)) (fun k => x (e k)) = barycenter s w x := by
  have hsum : ∀ F : ι → ℝ, ∑ k ∈ t, F (e k) = ∑ i ∈ s, F i := fun F => Finset.sum_equiv e he fun _ _ => rfl
  refine eq_barycenter_of_minimal s w x h0 h1 ?_
  have h := barycenter_minimal t (fun k => w (e k)) (fun k => x (e k)) (fun k hk => h0 _ ((he k).1 hk))
    ((hsum w).trans h1) (barycenter s w x)
  rwa [hsum fun i => w i * dist (barycenter s w x) (x i) ^ 2,
    hsum fun i => w i * dist (barycenter t (fun k => w (e k)) fun k => x (e k)) (x i) ^ 2] at h

end Barycenters

end RationalAbcReading.Lifts.HadamardSpace.ProjectionProof
end

namespace RationalAbcReading.Lifts.HadamardSpace

/-- The two projection choices agree on nonempty closed convex sets.
The archive does not prescribe a fallback for any other set. -/
theorem metricProjection_eq_proj {X : Type*} [MetricSpace X] [HadamardSpace X]
    {K : Set X} (hK : ClosedConvex K) (z : X) : metricProjection K z = proj K z :=
  (eq_proj_iff hK z _).2 (ProjectionProof.metricProjection_spec hK z)

end RationalAbcReading.Lifts.HadamardSpace

end
