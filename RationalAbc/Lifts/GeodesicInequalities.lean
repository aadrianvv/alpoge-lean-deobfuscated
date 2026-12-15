import RationalAbc.Lifts.ConeDefinitions
import RationalAbc.Lifts.FlatTriangle
import RationalAbc.Lifts.Projection
import Mathlib.Geometry.Euclidean.Triangle
import Mathlib.Topology.MetricSpace.IsometricSMul

/-!
# Four-point bounds and the Hadamard condition

In project 11, P.M77540 uses the CAT(0) squared-distance inequality
to characterize a point on a segment by just two distance bounds.
This gives constant speed, the subsegment identity and a test for a
nonexpanding map to preserve a segment. Two applications of the same
inequality give a weighted estimate on four points. At half weight it
bounds the sum of the squared diagonals by the four squared sides.
Optimizing the weight gives Reshetnyak's inequality.

P.M08623 passes a midpoint inequality on a dense subset to the whole
complete space. The candidate midpoints can initially lie anywhere
in the ambient space. First extend the test-point inequality by density.
The endpoints of approximating segments converge, so the candidate
midpoints form a Cauchy sequence. Completeness supplies the limit.

P.M03765 exports these results. Isometries preserve parametrized segments,
so their ranges are convex. If two isometries agree at the endpoints of
a segment, they agree along it. This gives convexity of their equalizer.
-/

noncomputable section

-- P.M27586, lines 26–61. Expose the endpoint argument needed below.
-- The original helpers in MetricCone are private to that file.
open Filter Topology Set
namespace RationalAbcReading.Lifts.HadamardSpace.GeodesicProof

variable {X : Type*} [MetricSpace X]

def SatisfiesCN (x y : X) (t : ℝ) (p : X) : Prop :=
  ∀ z, dist z p ^ 2 ≤ (1 - t) * dist z x ^ 2 + t * dist z y ^ 2 - t * (1 - t) * dist x y ^ 2

variable {x y p q : X} {s t : ℝ}

theorem SatisfiesCN.dist_left_le (h : SatisfiesCN x y t p) (ht : t ∈ Icc (0:ℝ) 1) : dist x p ≤ t * dist x y := by
  refine le_of_sq_le_sq ?_ (mul_nonneg ht.1 dist_nonneg)
  have := h x
  rw [dist_self] at this
  linarith

theorem SatisfiesCN.dist_right_le (h : SatisfiesCN x y t p) (ht : t ∈ Icc (0:ℝ) 1) : dist p y ≤ (1 - t) * dist x y := by
  refine le_of_sq_le_sq ?_ (mul_nonneg (sub_nonneg.2 ht.2) dist_nonneg)
  have := h y
  rw [dist_self, dist_comm y x, dist_comm y p] at this
  linarith

theorem SatisfiesCN.left (h : SatisfiesCN x y t p) (ht : t ∈ Icc (0:ℝ) 1) : dist x p = t * dist x y := by
  linarith [h.dist_left_le ht, h.dist_right_le ht, dist_triangle x p y]

theorem SatisfiesCN.right (h : SatisfiesCN x y t p) (ht : t ∈ Icc (0:ℝ) 1) : dist p y = (1 - t) * dist x y := by
  linarith [h.dist_left_le ht, h.dist_right_le ht, dist_triangle x p y]

theorem SatisfiesCN.dist_eq (hp : SatisfiesCN x y s p) (hq : SatisfiesCN x y t q) (hs : s ∈ Icc (0:ℝ) 1) (ht : t ∈ Icc (0:ℝ) 1) :
    dist p q = |s - t| * dist x y := by
  apply le_antisymm
  · refine le_of_sq_le_sq ?_ (mul_nonneg (abs_nonneg _) dist_nonneg)
    have := hq p
    rw [dist_comm p x, hp.left hs, hp.right hs] at this
    rw [mul_pow, sq_abs]
    linarith
  · have := abs_dist_sub_le p q x
    rwa [dist_comm p x, dist_comm q x, hp.left hs, hq.left ht, ← sub_mul, abs_mul,
      abs_of_nonneg dist_nonneg] at this

end RationalAbcReading.Lifts.HadamardSpace.GeodesicProof

/-! ## Distances along segments and four-point comparisons (P.M77540) -/

open Filter Topology Set
namespace RationalAbcReading.Lifts.HadamardSpace.GeodesicProof
variable {X : Type*} [MetricSpace X] [HadamardSpace X]

theorem geodesic_satisfies_cn (x y : X) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) : SatisfiesCN x y t (geodesic x y t) := fun z => cn_inequality x y z ht

theorem half_mem_unit_interval : (1 / 2 : ℝ) ∈ Icc (0:ℝ) 1 := ⟨by norm_num, by norm_num⟩

theorem dist_from_start (x y : X) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) : dist x (geodesic x y t) = t * dist x y :=
  (geodesic_satisfies_cn x y ht).left ht

theorem dist_to_end (x y : X) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) : dist (geodesic x y t) y = (1 - t) * dist x y :=
  (geodesic_satisfies_cn x y ht).right ht

theorem dist_on_segment (x y : X) {s t : ℝ} (hs : s ∈ Icc (0:ℝ) 1) (ht : t ∈ Icc (0:ℝ) 1) :
    dist (geodesic x y s) (geodesic x y t) = |s - t| * dist x y := (geodesic_satisfies_cn x y hs).dist_eq (geodesic_satisfies_cn x y ht) hs ht

theorem unique_of_endpoint_bounds {x y p : X} {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) (h₁ : dist x p ≤ t * dist x y)
    (h₂ : dist p y ≤ (1 - t) * dist x y) : p = geodesic x y t := by
  have e₁ : dist p x = t * dist x y := by linarith [dist_triangle x p y, dist_comm p x]
  have e₂ : dist p y = (1 - t) * dist x y := by linarith [dist_triangle x p y]
  have h := cn_inequality x y p ht
  rw [e₁, e₂] at h
  exact dist_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm (by linarith) (sq_nonneg _)))

theorem geodesic_zero (x y : X) : geodesic x y 0 = x := (unique_of_endpoint_bounds (by simp) (by simp) (by simp)).symm

theorem geodesic_flip (x y : X) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) : geodesic x y t = geodesic y x (1 - t) := by
  refine unique_of_endpoint_bounds ⟨by linarith [ht.2], by linarith [ht.1]⟩ ?_ ?_
  · rw [dist_comm, dist_to_end x y ht, dist_comm]
  · rw [dist_comm, dist_from_start x y ht, dist_comm, sub_sub_cancel]

theorem mid_symmetric (x y : X) : mid x y = mid y x := by
  rw [mid, geodesic_flip x y half_mem_unit_interval, mid]
  norm_num

theorem midpoint_bound (x y z : X) : dist z (mid x y) ^ 2 ≤ (dist z x ^ 2 + dist z y ^ 2) / 2 - dist x y ^ 2 / 4 := by
  linarith [show dist z (mid x y) ^ 2 ≤ _ from cn_inequality x y z half_mem_unit_interval]

theorem convex_combination_mem_unit_interval {r s t : ℝ} (hr : r ∈ Icc (0:ℝ) 1) (hs : s ∈ Icc (0:ℝ) 1) (ht : t ∈ Icc (0:ℝ) 1) :
    (1 - t) * r + t * s ∈ Icc (0:ℝ) 1 :=
  convex_Icc (0:ℝ) 1 hr hs (sub_nonneg.2 ht.2) ht.1 (sub_add_cancel 1 t)

theorem geodesic_subsegment (x y : X) {r s t : ℝ} (hr : r ∈ Icc (0:ℝ) 1) (hs : s ∈ Icc (0:ℝ) 1)
    (ht : t ∈ Icc (0:ℝ) 1) : geodesic (geodesic x y r) (geodesic x y s) t = geodesic x y ((1 - t) * r + t * s) := by
  have hu := convex_combination_mem_unit_interval hr hs ht
  refine (unique_of_endpoint_bounds ht (le_of_eq ?_) (le_of_eq ?_)).symm
  · rw [dist_on_segment x y hr hu, dist_on_segment x y hr hs, show r - ((1 - t) * r + t * s) = t * (r - s) by ring,
      abs_mul, abs_of_nonneg ht.1, mul_assoc]
  · rw [dist_on_segment x y hu hs, dist_on_segment x y hr hs,
      show (1 - t) * r + t * s - s = (1 - t) * (r - s) by ring, abs_mul, abs_of_nonneg (sub_nonneg.2 ht.2),
      mul_assoc]

theorem map_segment_of_preserved_distance {Y : Type*} [MetricSpace Y] [HadamardSpace Y] {f : X → Y} (hf : LipschitzWith 1 f) {x y : X}
    (h : dist (f x) (f y) = dist x y) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) : f (geodesic x y t) = geodesic (f x) (f y) t := by
  refine unique_of_endpoint_bounds ht ?_ ?_
  · simpa [h, dist_from_start x y ht] using hf.dist_le_mul x (geodesic x y t)
  · simpa [h, dist_to_end x y ht] using hf.dist_le_mul (geodesic x y t) y

theorem dist_le_of_common_start (x y y' : X) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    dist (geodesic x y t) (geodesic x y' t) ≤ t * dist y y' := by
  refine le_of_sq_le_sq ?_ (mul_nonneg ht.1 dist_nonneg)
  have h₁ := cn_inequality x y' (geodesic x y t) ht
  have h₂ := mul_le_mul_of_nonneg_left (cn_inequality x y y' ht) ht.1
  rw [dist_comm _ x, dist_from_start x y ht, dist_comm _ y'] at h₁
  rw [dist_comm y' x, dist_comm y' y] at h₂
  linarith

theorem convex_distance (x y x' y' : X) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    dist (geodesic x y t) (geodesic x' y' t) ≤ (1 - t) * dist x x' + t * dist y y' := by
  have h₁ := dist_le_of_common_start x y y' ht
  have h₂ := dist_le_of_common_start y' x x' (t := 1 - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩
  rw [← geodesic_flip x y' ht, ← geodesic_flip x' y' ht] at h₂
  linarith [dist_triangle (geodesic x y t) (geodesic x y' t) (geodesic x' y' t)]

theorem continuous_interpolation {α : Type*} {l : Filter α} {x y : α → X} {t : α → ℝ} {a b : X} {τ : ℝ}
    (hx : Tendsto x l (𝓝 a)) (hy : Tendsto y l (𝓝 b)) (ht : Tendsto t l (𝓝 τ)) (h : ∀ i, t i ∈ Icc (0:ℝ) 1)
    (hτ : τ ∈ Icc (0:ℝ) 1) : Tendsto (fun i => geodesic (x i) (y i) (t i)) l (𝓝 (geodesic a b τ)) := by
  rw [tendsto_iff_dist_tendsto_zero] at hx hy ⊢
  have hlim := (((ht.const_sub 1).mul hx).add (ht.mul hy)).add ((ht.sub_const τ).abs.mul_const (dist a b))
  simp only [mul_zero, sub_self, abs_zero, zero_mul, add_zero] at hlim
  refine squeeze_zero (fun _ => dist_nonneg) (fun i => ?_) hlim
  rw [← dist_on_segment a b (h i) hτ]
  linarith [convex_distance (x i) (y i) a b (h i), dist_triangle (geodesic (x i) (y i) (t i)) (geodesic a b (t i)) (geodesic a b τ)]

-- Weight the two CN estimates by 1 − t and t, then use the triangle inequality.

theorem weighted_four_point_bound (x x' y y' : X) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    t * (1 - t) * (dist x y' ^ 2 + dist x' y ^ 2 - dist x y ^ 2 - dist x' y' ^ 2)
      ≤ (1 - t) ^ 2 * dist x x' ^ 2 + t ^ 2 * dist y y' ^ 2 := by
  have ht' := sub_nonneg.2 ht.2
  have h₁ := mul_le_mul_of_nonneg_left (cn_inequality x' y x ht) ht'
  have h₂ := mul_le_mul_of_nonneg_left (cn_inequality x' y y' ht) ht.1
  have h₃ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ dist_nonneg (dist_triangle_right x y' (geodesic x' y t)) 2)
    (mul_nonneg ht.1 ht')
  rw [dist_comm y' x', dist_comm y' y] at h₂
  linarith [sq_nonneg ((1 - t) * dist x (geodesic x' y t) - t * dist y' (geodesic x' y t))]

theorem quadrilateral_bound (a b c d : X) :
    dist a c ^ 2 + dist b d ^ 2 ≤ dist a b ^ 2 + dist b c ^ 2 + dist c d ^ 2 + dist d a ^ 2 := by
  have h := weighted_four_point_bound a b d c half_mem_unit_interval
  rw [dist_comm a d, dist_comm d c] at h
  linarith

-- With positive opposite side lengths a, b, choose t = a / (a + b).

theorem reshetnyak_by_optimization (x x' y y' : X) : dist x y' ^ 2 + dist x' y ^ 2 - dist x y ^ 2 - dist x' y' ^ 2
    ≤ 2 * dist x x' * dist y y' := by
  rcases eq_or_ne x x' with rfl | hx
  · simp
  rcases eq_or_ne y y' with rfl | hy
  · simp
  have ha := dist_pos.2 hx
  have hb := dist_pos.2 hy
  have hab := add_pos ha hb
  have h := weighted_four_point_bound x x' y y' (t := dist x x' / (dist x x' + dist y y'))
    ⟨by positivity, (div_le_one hab).2 (by linarith)⟩
  rw [show 1 - dist x x' / (dist x x' + dist y y') = dist y y' / (dist x x' + dist y y') by field_simp; ring] at h
  refine le_of_mul_le_mul_left (h.trans_eq ?_) (mul_pos (div_pos ha hab) (div_pos hb hab))
  ring

end RationalAbcReading.Lifts.HadamardSpace.GeodesicProof

/-! ## Closed convex sets, dense subsets and Hilbert spaces (P.M08623) -/

open Filter Topology Set
namespace RationalAbcReading.Lifts.HadamardSpace.GeodesicProof
variable {X : Type*} [MetricSpace X]

section
variable [HadamardSpace X]

theorem closure_convex {K : Set X} (h : GeodesicallyConvex K) : GeodesicallyConvex (closure K) := by
  intro a ha b hb t ht
  obtain ⟨x, hx, hxa⟩ := mem_closure_iff_seq_limit.1 ha
  obtain ⟨y, hy, hyb⟩ := mem_closure_iff_seq_limit.1 hb
  exact mem_closure_iff_seq_limit.2 ⟨fun n => geodesic (x n) (y n) t, fun n => h _ (hx n) _ (hy n) t ht,
    continuous_interpolation hxa hyb tendsto_const_nhds (fun _ => ht) ht⟩

theorem range_is_closed_convex {Y : Type*} [MetricSpace Y] [HadamardSpace Y] [Nonempty X] {f : X → Y} (hf : Isometry f) :
    ClosedConvex (range f) := by
  refine ⟨hf.isClosedEmbedding.isClosed_range, ?_, range_nonempty f⟩
  rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩ t ht
  exact ⟨geodesic x y t, map_segment_of_preserved_distance hf.lipschitzWith (hf.dist_eq x y) ht⟩

theorem hadamardSpace_subtype {K : Set X} (h : ClosedConvex K) : HadamardSpace K where
  toCompleteSpace := h.closed.completeSpace_coe
  exists_midpoint x y := ⟨⟨mid (x : X) y, h.convex _ x.2 _ y.2 _ half_mem_unit_interval⟩, fun z => midpoint_bound (x : X) y z⟩

end

theorem cauchySeq_of_convergent_endpoints {x y m : ℕ → X} {a b : X} (hx : Tendsto x atTop (𝓝 a)) (hy : Tendsto y atTop (𝓝 b))
    (hm : ∀ n, SatisfiesCN (x n) (y n) (1 / 2) (m n)) : CauchySeq m := by
  rw [cauchySeq_iff_tendsto_dist_atTop_0]
  have p₁ : Tendsto (Prod.fst : ℕ × ℕ → ℕ) atTop atTop := by
    rw [← prod_atTop_atTop_eq]
    exact tendsto_fst
  have p₂ : Tendsto (Prod.snd : ℕ × ℕ → ℕ) atTop atTop := by
    rw [← prod_atTop_atTop_eq]
    exact tendsto_snd
  have d₁ := (hx.dist hy).comp p₁
  have d₂ := (hx.dist hy).comp p₂
  have hlim := ((((((d₁.div_const 2).add ((hx.comp p₁).dist (hx.comp p₂))).pow 2).add
    (((d₁.div_const 2).add ((hy.comp p₁).dist (hy.comp p₂))).pow 2)).div_const 2).sub
    ((d₂.pow 2).div_const 4)).sqrt
  rw [dist_self, dist_self, show ((dist a b / 2 + 0) ^ 2 + (dist a b / 2 + 0) ^ 2) / 2 - dist a b ^ 2 / 4 = 0 by ring,
    Real.sqrt_zero] at hlim
  refine squeeze_zero (fun _ => dist_nonneg) (fun n => Real.le_sqrt_of_sq_le ?_) hlim
  have h₁ : dist (m n.1) (x n.2) ≤ dist (x n.1) (y n.1) / 2 + dist (x n.1) (x n.2) := by
    linarith [(hm n.1).dist_left_le half_mem_unit_interval, dist_triangle_left (m n.1) (x n.2) (x n.1)]
  have h₂ : dist (m n.1) (y n.2) ≤ dist (x n.1) (y n.1) / 2 + dist (y n.1) (y n.2) := by
    linarith [(hm n.1).dist_right_le half_mem_unit_interval, dist_triangle (m n.1) (y n.1) (y n.2)]
  simp only [Function.comp]
  linarith [hm n.2 (m n.1), pow_le_pow_left₀ dist_nonneg h₁ 2, pow_le_pow_left₀ dist_nonneg h₂ 2]

-- The midpoint witness need not lie in D.

theorem hadamard_of_dense_cn [CompleteSpace X] {D : Set X} (hD : Dense D) (h : ∀ x ∈ D, ∀ y ∈ D, ∃ m, ∀ z ∈ D,
    dist z m ^ 2 ≤ (dist z x ^ 2 + dist z y ^ 2) / 2 - dist x y ^ 2 / 4) : HadamardSpace X := by
  refine ⟨fun a b => ?_⟩
  obtain ⟨x, hx, hxa⟩ := mem_closure_iff_seq_limit.1 (hD a)
  obtain ⟨y, hy, hyb⟩ := mem_closure_iff_seq_limit.1 (hD b)
  choose m hm using fun n => h _ (hx n) _ (hy n)
  have hm' : ∀ n z, dist z (m n) ^ 2 ≤ (dist z (x n) ^ 2 + dist z (y n) ^ 2) / 2 - dist (x n) (y n) ^ 2 / 4 :=
    fun n z => hD.induction (hm n) (isClosed_le (by fun_prop) (by fun_prop)) z
  obtain ⟨c, hc⟩ := cauchySeq_tendsto_of_complete
    (cauchySeq_of_convergent_endpoints (m := m) hxa hyb fun n z => by linarith [hm' n z])
  refine ⟨c, fun z => le_of_tendsto_of_tendsto' ((tendsto_const_nhds.dist hc).pow 2) ?_ fun n => hm' n z⟩
  exact ((((tendsto_const_nhds.dist hxa).pow 2).add ((tendsto_const_nhds.dist hyb).pow 2)).div_const 2).sub
    (((hxa.dist hyb).pow 2).div_const 4)

theorem hilbert_midpoints {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] :
    HadamardSpace E := ⟨fun x y => ⟨midpoint ℝ x y, fun z => by
  linarith [EuclideanGeometry.dist_sq_add_dist_sq_eq_two_mul_dist_midpoint_sq_add_half_dist_sq z x y]⟩⟩

end RationalAbcReading.Lifts.HadamardSpace.GeodesicProof

/-! ## Isometries and geodesic convexity (P.M03765) -/

namespace RationalAbcReading.Lifts
universe u

namespace HadamardSpace
variable {X : Type*} [MetricSpace X] [HadamardSpace X]
-- The CAT(0) bound at t = 1/2 gives the midpoint estimate.
theorem cn_mid (x y z : X) : dist z (mid x y) ^ 2 ≤ (dist z x ^ 2 + dist z y ^ 2) / 2 - dist x y ^ 2 / 4 :=
  GeodesicProof.midpoint_bound x y z

theorem tendsto_geodesic {α : Type*} {l : Filter α} {x y : α → X} {t : α → ℝ} {a b : X} {τ : ℝ}
    (hx : Tendsto x l (𝓝 a)) (hy : Tendsto y l (𝓝 b)) (ht : Tendsto t l (𝓝 τ)) (h : ∀ i, t i ∈ Set.Icc (0:ℝ) 1)
    (hτ : τ ∈ Set.Icc (0:ℝ) 1) : Tendsto (fun i => geodesic (x i) (y i) (t i)) l (𝓝 (geodesic a b τ)) :=
  GeodesicProof.continuous_interpolation hx hy ht h hτ
-- One interior equality forces the Euclidean distance formula on the other sides.
theorem flat_triangle_dist_sq {x y z : X} {τ : ℝ} (hτ : τ ∈ Set.Ioo (0:ℝ) 1) (h : dist z (geodesic x y τ) ^ 2 =
    (1 - τ) * dist z x ^ 2 + τ * dist z y ^ 2 - τ * (1 - τ) * dist x y ^ 2) {s t : ℝ}
    (hs : s ∈ Set.Icc (0:ℝ) 1) (ht : t ∈ Set.Icc (0:ℝ) 1) : dist (geodesic z x s) (geodesic z y t) ^ 2 =
      s ^ 2 * dist z x ^ 2 + t ^ 2 * dist z y ^ 2 - s * t * (dist z x ^ 2 + dist z y ^ 2 - dist x y ^ 2) :=
  CNEquality.dist_sq hτ h hs ht
-- Apply geodesic preservation to the isometry given by scalar action.
theorem isometric_smul_geodesic {G : Type*} [SMul G X] [IsIsometricSMul G X] (g : G) (x y : X) {t : ℝ}
    (ht : t ∈ Set.Icc (0:ℝ) 1) : g • geodesic x y t = geodesic (g • x) (g • y) t := isometry_map_geodesic (isometry_smul X g) x y ht

theorem GeodesicallyConvex.closure {K : Set X} (h : GeodesicallyConvex K) : GeodesicallyConvex (closure K) :=
  GeodesicProof.closure_convex h

theorem GeodesicallyConvex.iInter {ι : Sort*} {K : ι → Set X} (h : ∀ i, GeodesicallyConvex (K i)) : GeodesicallyConvex (⋂ i, K i) :=
  fun x hx y hy t ht => Set.mem_iInter.2 fun i => h i x (Set.mem_iInter.1 hx i) y (Set.mem_iInter.1 hy i) t ht

theorem GeodesicallyConvex.inter {K K' : Set X} (h : GeodesicallyConvex K) (h' : GeodesicallyConvex K') : GeodesicallyConvex (K ∩ K') :=
  fun x hx y hy t ht => ⟨h x hx.1 y hy.1 t ht, h' x hx.2 y hy.2 t ht⟩

theorem ClosedConvex.univ [Nonempty X] : ClosedConvex (Set.univ : Set X) := ⟨isClosed_univ, fun _ _ _ _ _ _ => trivial, by simp⟩

theorem ClosedConvex.inter {K K' : Set X} (h : ClosedConvex K) (h' : ClosedConvex K') (ne : (K ∩ K').Nonempty) : ClosedConvex (K ∩ K') :=
  ⟨h.closed.inter h'.closed, h.convex.inter h'.convex, ne⟩

theorem ClosedConvex.iInter {ι : Sort*} {K : ι → Set X} (h : ∀ i, ClosedConvex (K i)) (ne : (⋂ i, K i).Nonempty) :
    ClosedConvex (⋂ i, K i) := ⟨isClosed_iInter fun i => (h i).closed, .iInter fun i => (h i).convex, ne⟩

theorem geodesicallyConvex_equalizer {Y : Type*} [MetricSpace Y] [HadamardSpace Y] {f g : X → Y} (hf : Isometry f)
    (hg : Isometry g) : GeodesicallyConvex {x | f x = g x} := fun x hx y hy t ht => by
  simp only [Set.mem_ofPred_eq] at hx hy ⊢
  rw [isometry_map_geodesic hf x y ht, isometry_map_geodesic hg x y ht, hx, hy]

theorem closedConvex_range {Y : Type*} [MetricSpace Y] [HadamardSpace Y] [Nonempty X] {f : X → Y} (hf : Isometry f) :
    ClosedConvex (Set.range f) :=
  GeodesicProof.range_is_closed_convex hf
-- The inclusion of a closed convex subtype is an isometry.
theorem ClosedConvex.coe_geodesic {K : Set X} (h : ClosedConvex K) (x y : K) {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) :
    ((haveI := h.hadamardSpace; geodesic x y t : K) : X) = geodesic (x : X) y t :=
  haveI := h.hadamardSpace; isometry_map_geodesic isometry_subtype_coe x y ht

omit [HadamardSpace X] in
theorem of_dense_midpoints [CompleteSpace X] {D : Set X} (hD : Dense D) (h : ∀ x ∈ D, ∀ y ∈ D, ∃ m, ∀ z ∈ D,
    dist z m ^ 2 ≤ (dist z x ^ 2 + dist z y ^ 2) / 2 - dist x y ^ 2 / 4) : HadamardSpace X :=
  GeodesicProof.hadamard_of_dense_cn hD h

instance (priority := 100) of_innerProductSpace {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] : HadamardSpace E :=
  GeodesicProof.hilbert_midpoints

end HadamardSpace

end RationalAbcReading.Lifts

end
