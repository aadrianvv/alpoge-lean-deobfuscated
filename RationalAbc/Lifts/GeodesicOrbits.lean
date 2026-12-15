import RationalAbc.Lifts.GeodesicMeans
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.GroupTheory.GroupAction.Basic

/-!
# Fixed points and averages of finite orbits

Project 11, P.M96164. Minimize the supremum of squared distances to a
nonempty bounded set. Quadratic growth at the minimizer forces uniqueness,
so every isometry preserving the set fixes this center. Projection shows
that it belongs to every nonempty closed convex set containing the set.
In particular a group acting by isometries with a bounded orbit has a
fixed point. No finiteness assumption enters this first step.

For a finite group, the uniform barycenter of the orbit is fixed because
left multiplication reindexes the sum. On the fixed-point set, averaging
the squared distances to orbit points just recovers squared distance to
the starting point. Thus the barycenter equals the projection onto that
set. P.M64211 collects this identity and the projection and variance laws.

P.M86073 instead averages one point at a time along geodesics. For a word
of length n + 1, append its next point with weight 1 / (n + 2). Summing
the CAT(0) bound over the last choice and applying the variance inequality
improves the mean squared error from R / (n + 1) to R / (n + 2), where R
is the starting squared distance to the fixed-point set. The average is
over all words, including repetitions.
-/

noncomputable section

/-! ## Centers and isometric actions (P.M96164) -/

section
open Filter Topology
open scoped BigOperators
namespace RationalAbcReading.Lifts.HadamardSpace.ProjectionProof
variable {X : Type*} [MetricSpace X] [HadamardSpace X]

-- Take the supremum over the subtype S. Boundedness justifies use of the real supremum.
theorem exists_invariant_center {S : Set X} (ne : S.Nonempty) {x : X} {r : ℝ} (h : ∀ s ∈ S, dist s x ≤ r) :
    ∃ c, (∀ s ∈ S, dist s c ≤ r) ∧ (∀ e : X ≃ᵢ X, e '' S = S → e c = c) ∧ ∀ K, ClosedConvex K → S ⊆ K → c ∈ K := by
  have : Nonempty X := ⟨x⟩
  have : Nonempty S := ne.to_subtype
  let f : X → ℝ := fun y => ⨆ s : S, dist (s : X) y ^ 2
  have hbdd : ∀ y, BddAbove (Set.range fun s : S => dist (s : X) y ^ 2) := fun y => ⟨(r + dist x y) ^ 2, by
    rintro _ ⟨s, rfl⟩
    exact pow_le_pow_left₀ dist_nonneg ((dist_triangle _ x y).trans (by linarith [h s s.2])) 2⟩
  have hle : ∀ y c, f y ≤ c ↔ ∀ s ∈ S, dist s y ^ 2 ≤ c := fun y c =>
    (ciSup_le_iff (hbdd y)).trans Subtype.forall
  have dist_sq_le_sup : ∀ y, ∀ s ∈ S, dist s y ^ 2 ≤ f y := fun y => (hle y _).1 le_rfl
  have hconv : StronglyGeodesicallyConvex f := fun y z t ht => (hle _ _).2 fun s hs => (cn_inequality y z s ht).trans (by
    linarith [mul_le_mul_of_nonneg_left (dist_sq_le_sup y s hs) (sub_nonneg.2 ht.2),
      mul_le_mul_of_nonneg_left (dist_sq_le_sup z s hs) ht.1])
  have hl : ∀ c, IsClosed {y | f y ≤ c} := fun c => by
    simp only [hle, Set.ofPred_forall]
    exact isClosed_iInter fun s => isClosed_iInter fun _ => isClosed_le (by fun_prop) continuous_const
  obtain ⟨s₀, hs₀⟩ := ne
  obtain ⟨c, -, hc⟩ := hconv.exists_minimizer_with_growth ClosedConvex.univ hl fun y => (sq_nonneg _).trans (dist_sq_le_sup y s₀ hs₀)
  have huniq : ∀ y, f y ≤ f c → y = c := fun y hy =>
    (eq_of_dist_sq_nonpos (by linarith [hc y trivial])).symm
  refine ⟨c, fun s hs => ?_, fun e he => huniq _ ((hle _ _).2 fun s hs => ?_), fun K hK hSK => ?_⟩
  · have hx : f x ≤ r ^ 2 := (hle _ _).2 fun s hs => pow_le_pow_left₀ dist_nonneg (h s hs) 2
    refine (pow_le_pow_iff_left₀ dist_nonneg (dist_nonneg.trans (h s hs)) two_ne_zero).1 ?_
    linarith [dist_sq_le_sup c s hs, hc x trivial, sq_nonneg (dist c x)]
  · rw [← he] at hs
    obtain ⟨s', hs', rfl⟩ := hs
    rw [e.dist_eq]
    exact dist_sq_le_sup c s' hs'
  · have hp : metricProjection K c = c := huniq _ ((hle _ _).2 fun s hs => by
      have := (metricProjection_spec hK c).2 s (hSK hs)
      rw [dist_comm c s, dist_comm (metricProjection K c) s] at this
      linarith [dist_sq_le_sup c s hs, sq_nonneg (dist c (metricProjection K c))])
    rw [← hp]
    exact metricProjection_mem hK c

variable {G : Type*} [Group G] [MulAction G X] [IsIsometricSMul G X]

theorem exists_fixedPoint_in_closedConvex {K : Set X} (hK : ClosedConvex K) (x : X) (r : ℝ) (hx : ∀ g : G, g • x ∈ K)
    (h : ∀ g : G, dist (g • x) x ≤ r) : ∃ p ∈ K, (∀ g : G, g • p = p) ∧ dist p x ≤ r := by
  obtain ⟨c, hr, hfix, hmem⟩ := exists_invariant_center (S := MulAction.orbit G x) (MulAction.nonempty_orbit x) (x := x)
    (r := r) (by rintro _ ⟨g, rfl⟩; exact h g)
  refine ⟨c, hmem K hK (by rintro _ ⟨g, rfl⟩; exact hx g), fun g => ?_, ?_⟩
  · exact hfix (IsometryEquiv.constSMul g) (MulAction.smul_orbit g x)
  · rw [dist_comm]
    exact hr x (MulAction.mem_orbit_self x)

theorem exists_fixedPoint_of_bounded_orbit (x : X) (r : ℝ) (h : ∀ g : G, dist (g • x) x ≤ r) :
    ∃ p, (∀ g : G, g • p = p) ∧ dist p x ≤ r := by
  have : Nonempty X := ⟨x⟩
  obtain ⟨p, -, hp⟩ := exists_fixedPoint_in_closedConvex ClosedConvex.univ x r (fun _ => trivial) h
  exact ⟨p, hp⟩

theorem closedConvex_fixedPoints (h : (MulAction.fixedPoints G X).Nonempty) : ClosedConvex (MulAction.fixedPoints G X) := by
  refine ⟨?_, fun x hx y hy t ht g => geodesicallyConvex_equalizer (isometry_smul X g) isometry_id x (hx g) y (hy g) t ht, h⟩
  have : MulAction.fixedPoints G X = ⋂ g : G, {x | g • x = x} := by
    ext x
    simp [MulAction.mem_fixedPoints]
  rw [this]
  exact isClosed_iInter fun g => isClosed_eq (isometry_smul X g).continuous continuous_id

theorem orbit_barycenter_eq_projection [Nonempty X] [Fintype G] (y : X) :
    barycenter Finset.univ (fun _ : G => (1 / Fintype.card G : ℝ)) (fun g => g • y) =
      metricProjection (MulAction.fixedPoints G X) y := by
  have hcard : (Fintype.card G : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  have h0 : ∀ g ∈ (Finset.univ : Finset G), (0:ℝ) ≤ 1 / Fintype.card G := fun _ _ => by positivity
  have h1 : ∑ _g : G, (1 / Fintype.card G : ℝ) = 1 := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one_div_cancel hcard]
  set b := barycenter Finset.univ (fun _ : G => (1 / Fintype.card G : ℝ)) (fun g => g • y) with hb
  have hfix : b ∈ MulAction.fixedPoints G X := fun g => by
    have hm := isometry_barycenter Finset.univ _ (fun k : G => k • y) h0 h1 (isometry_smul X g)
    have he := barycenter_reindex Finset.univ _ (fun k : G => k • y) h0 h1 Finset.univ (Equiv.mulLeft g) (by simp)
    simp only [Equiv.coe_mulLeft, mul_smul] at he
    exact hm.trans he
  have hF : ClosedConvex (MulAction.fixedPoints G X) := closedConvex_fixedPoints ⟨b, hfix⟩
  have hsum : ∀ z ∈ MulAction.fixedPoints G X,
      ∑ g : G, (1 / Fintype.card G : ℝ) * dist z (g • y) ^ 2 = dist y z ^ 2 := fun z hz => by
    have hd : ∀ g : G, dist z (g • y) = dist y z := fun g => by
      conv_lhs => rw [← hz g]
      rw [dist_smul, dist_comm]
    simp only [hd]
    rw [← Finset.sum_mul, h1, one_mul]
  refine eq_metricProjection_of_dist_le hF hfix ((pow_le_pow_iff_left₀ dist_nonneg dist_nonneg two_ne_zero).1 ?_)
  rw [← hsum b hfix, ← hsum _ (metricProjection_mem hF y)]
  exact barycenter_minimal Finset.univ _ (fun g : G => g • y) h0 h1 _

end RationalAbcReading.Lifts.HadamardSpace.ProjectionProof
end

/-! ## Projection and barycenter laws (P.M64211) -/

section
open Filter Topology
open scoped NNReal ENNReal BigOperators
namespace RationalAbcReading.Lifts
universe u

namespace HadamardSpace
variable {X : Type*} [MetricSpace X] [HadamardSpace X]

theorem metricProjection_spec {K : Set X} (h : ClosedConvex K) (x : X) :
    metricProjection K x ∈ K ∧ ∀ y ∈ K, dist x (metricProjection K x) ^ 2 + dist (metricProjection K x) y ^ 2 ≤ dist x y ^ 2 :=
  (exists_metricProjection K x).choose_spec h

theorem metricProjection_mem {K : Set X} (h : ClosedConvex K) (x : X) : metricProjection K x ∈ K := (metricProjection_spec h x).1

theorem variance_inequality [Nonempty X] {ι : Type*} (s : Finset ι) (w : ι → ℝ) (x : ι → X) (h0 : ∀ i ∈ s, 0 ≤ w i)
    (h1 : ∑ i ∈ s, w i = 1) (z : X) : dist z (barycenter s w x) ^ 2 + ∑ i ∈ s, w i * dist (barycenter s w x) (x i) ^ 2 ≤
      ∑ i ∈ s, w i * dist z (x i) ^ 2 := (exists_barycenter s w x).choose_spec h0 h1 z

theorem dist_metricProjection_le {K : Set X} (h : ClosedConvex K) (x : X) {y : X} (hy : y ∈ K) : dist x (metricProjection K x) ≤ dist x y :=
  ProjectionProof.dist_metricProjection_le h x hy

theorem eq_metricProjection_of_dist_le {K : Set X} (h : ClosedConvex K) {x p : X} (hp : p ∈ K) (hd : dist x p ≤ dist x (metricProjection K x)) :
    p = metricProjection K x :=
  ProjectionProof.eq_metricProjection_of_dist_le h hp hd

theorem metricProjection_of_mem {K : Set X} (h : ClosedConvex K) {x : X} (hx : x ∈ K) : metricProjection K x = x :=
  ProjectionProof.metricProjection_of_mem h hx

theorem metricProjection_of_subset {K K' : Set X} (h : ClosedConvex K) (h' : ClosedConvex K') (hs : K ⊆ K') {x : X}
    (hx : metricProjection K' x ∈ K) : metricProjection K x = metricProjection K' x :=
  ProjectionProof.metricProjection_of_subset h h' hs hx

theorem isometry_metricProjection {Y : Type*} [MetricSpace Y] [HadamardSpace Y] {f : X → Y} (hf : Isometry f) {K : Set X}
    (h : ClosedConvex K) (x : X) : f (metricProjection K x) = metricProjection (f '' K) (f x) :=
  ProjectionProof.isometry_metricProjection hf h x

theorem metricProjection_lipschitz {K : Set X} (h : ClosedConvex K) : LipschitzWith 1 (metricProjection K) :=
  ProjectionProof.metricProjection_lipschitz h

theorem exists_fixedPoint_of_bounded_orbit {G : Type*} [Group G] [MulAction G X] [IsIsometricSMul G X] (x : X) (r : ℝ)
    (h : ∀ g : G, dist (g • x) x ≤ r) : ∃ p, (∀ g : G, g • p = p) ∧ dist p x ≤ r :=
  ProjectionProof.exists_fixedPoint_of_bounded_orbit x r h

theorem closedConvex_fixedPoints {G : Type*} [Group G] [MulAction G X] [IsIsometricSMul G X]
    (h : (MulAction.fixedPoints G X).Nonempty) : ClosedConvex (MulAction.fixedPoints G X) :=
  ProjectionProof.closedConvex_fixedPoints h

theorem tendsto_projection_iInter {ι : Type*} [SemilatticeSup ι] [Nonempty ι] {K : ι → Set X} (h : ∀ n, ClosedConvex (K n))
    (hK : Antitone K) (ne : (⋂ n, K n).Nonempty) (x : X) :
    Tendsto (fun n => metricProjection (K n) x) atTop (𝓝 (metricProjection (⋂ n, K n) x)) :=
  ProjectionProof.tendsto_projection_iInter h hK ne x

-- Return closed convexity of the limiting set together with convergence.
theorem tendsto_projection_closure_iUnion {ι : Type*} [SemilatticeSup ι] [Nonempty ι] {K : ι → Set X} (h : ∀ n, ClosedConvex (K n))
    (hK : Monotone K) (x : X) : ClosedConvex (closure (⋃ n, K n)) ∧
      Tendsto (fun n => metricProjection (K n) x) atTop (𝓝 (metricProjection (closure (⋃ n, K n)) x)) :=
  ⟨ProjectionProof.closedConvex_closure_iUnion h hK, ProjectionProof.tendsto_projection_closure_iUnion h hK x⟩

theorem exists_fixedPoint_in_closedConvex {G : Type*} [Group G] [MulAction G X] [IsIsometricSMul G X] {K : Set X} (hK : ClosedConvex K)
    (x : X) (r : ℝ) (hx : ∀ g : G, g • x ∈ K) (h : ∀ g : G, dist (g • x) x ≤ r) :
    ∃ p ∈ K, (∀ g : G, g • p = p) ∧ dist p x ≤ r :=
  ProjectionProof.exists_fixedPoint_in_closedConvex hK x r hx h

section Barycenters
variable [Nonempty X] {ι : Type*} (s : Finset ι) (w : ι → ℝ) (x : ι → X) (h0 : ∀ i ∈ s, 0 ≤ w i)
  (h1 : ∑ i ∈ s, w i = 1)
include h0 h1

theorem barycenter_mem {K : Set X} (hK : ClosedConvex K) (hx : ∀ i ∈ s, x i ∈ K) : barycenter s w x ∈ K :=
  ProjectionProof.barycenter_mem s w x h0 h1 hK hx

theorem isometry_barycenter {Y : Type*} [MetricSpace Y] [HadamardSpace Y] [Nonempty Y] {f : X → Y} (hf : Isometry f) :
    f (barycenter s w x) = barycenter s w fun i => f (x i) :=
  ProjectionProof.isometry_barycenter s w x h0 h1 hf

theorem dist_barycenter_le (y : ι → X) : dist (barycenter s w x) (barycenter s w y) ≤ ∑ i ∈ s, w i * dist (x i) (y i) :=
  ProjectionProof.dist_barycenter_le s w x h0 h1 y

theorem barycenter_reindex {κ : Type*} (t : Finset κ) (e : κ ≃ ι) (he : ∀ k, k ∈ t ↔ e k ∈ s) :
    barycenter t (fun k => w (e k)) (fun k => x (e k)) = barycenter s w x :=
  ProjectionProof.barycenter_reindex s w x h0 h1 t e he

end Barycenters
theorem orbit_barycenter_eq_projection [Nonempty X] {G : Type*} [Group G] [Fintype G] [MulAction G X] [IsIsometricSMul G X] (y : X) :
    barycenter Finset.univ (fun _ : G => (1 / Fintype.card G : ℝ)) (fun g => g • y) =
      metricProjection (MulAction.fixedPoints G X) y :=
  ProjectionProof.orbit_barycenter_eq_projection y
end HadamardSpace

end RationalAbcReading.Lifts
end

/-! ## Recursive averaging along orbits (P.M86073) -/

section
namespace RationalAbcReading.Lifts
namespace HadamardSpace
variable {X : Type*} [MetricSpace X] [HadamardSpace X]

theorem mean_weight_mem_unit_interval (n : ℕ) : (1 / (n + 2) : ℝ) ∈ Set.Icc (0:ℝ) 1 :=
  ⟨by positivity, (div_le_one (by positivity)).2 (by linarith [n.cast_nonneg (α := ℝ)])⟩

theorem inductiveMean_succ (x : ℕ → X) (n : ℕ) :
    inductiveMean x (n + 1) = geodesic (inductiveMean x n) (x (n + 1)) (1 / (n + 2)) := rfl

theorem inductiveMean_congr {x y : ℕ → X} (n : ℕ) (h : ∀ i ≤ n, x i = y i) : inductiveMean x n = inductiveMean y n := by
  induction n with
  | zero => exact h 0 le_rfl
  | succ n ih => rw [inductiveMean_succ, inductiveMean_succ, ih fun i hi => h i (hi.trans n.le_succ), h _ le_rfl]

theorem reciprocal_bound_step (n : ℕ) {D D' R : ℝ} (hD : D ≤ R / (n + 1))
    (h : D' ≤ (1 - 1 / (n + 2)) ^ 2 * D + (1 / (n + 2)) ^ 2 * R) : D' ≤ R / ((n + 1 : ℕ) + 1) := by
  refine h.trans ((add_le_add_left (mul_le_mul_of_nonneg_left hD (sq_nonneg _)) _).trans_eq ?_)
  push_cast
  field_simp
  ring

theorem dist_geodesic_sq_le_of_pythagorean {s u p : X} {α : ℝ} (hα : α ∈ Set.Icc (0:ℝ) 1)
    (h : dist s p ^ 2 + dist p u ^ 2 ≤ dist s u ^ 2) :
    dist (geodesic s u α) p ^ 2 ≤ (1 - α) ^ 2 * dist s p ^ 2 + α ^ 2 * dist u p ^ 2 := by
  have cn := cn_inequality s u p hα
  have drop := mul_le_mul_of_nonneg_left h (mul_nonneg hα.1 (sub_nonneg.2 hα.2))
  rw [dist_comm p, dist_comm p s, dist_comm p u] at cn
  rw [dist_comm p u] at drop
  linarith

section Orbit
variable {G : Type*} [Group G] [Fintype G] [MulAction G X] [IsIsometricSMul G X]

theorem closedConvex_fixedPoints_of_finite_group (y : X) : ClosedConvex (MulAction.fixedPoints G X) := by
  obtain ⟨p, hp, -⟩ := exists_fixedPoint_of_bounded_orbit (G := G) y (∑ g : G, dist (g • y) y) fun g =>
    Finset.single_le_sum (f := fun g : G => dist (g • y) y) (fun _ _ => dist_nonneg) (Finset.mem_univ g)
  exact closedConvex_fixedPoints ⟨p, hp⟩

theorem dist_smul_projection (y : X) (g : G) :
    dist (g • y) (metricProjection (MulAction.fixedPoints G X) y) = dist y (metricProjection (MulAction.fixedPoints G X) y) := by
  conv_lhs => rw [← metricProjection_mem (closedConvex_fixedPoints_of_finite_group (G := G) y) y g, dist_smul]

theorem sum_orbit_variance (y s : X) :
    Fintype.card G * (dist s (metricProjection (MulAction.fixedPoints G X) y) ^ 2 +
      dist y (metricProjection (MulAction.fixedPoints G X) y) ^ 2) ≤ ∑ g : G, dist s (g • y) ^ 2 := by
  have : Nonempty X := ⟨y⟩
  have card : (0 : ℝ) < Fintype.card G := Nat.cast_pos.2 Fintype.card_pos
  have var := variance_inequality Finset.univ (fun _ : G => (1 / Fintype.card G : ℝ)) (fun g => g • y)
    (fun _ _ => by positivity) (by simp [card.ne']) s
  simp only [orbit_barycenter_eq_projection, dist_comm (metricProjection _ y), dist_smul_projection, ← Finset.mul_sum, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul] at var
  rw [← mul_assoc, one_div_mul_cancel card.ne', one_mul, one_div, ← div_eq_inv_mul, le_div_iff₀ card] at var
  linarith

theorem sum_orbit_geodesic_dist_sq_le (y s : X) {α : ℝ} (hα : α ∈ Set.Icc (0:ℝ) 1) :
    ∑ g : G, dist (geodesic s (g • y) α) (metricProjection (MulAction.fixedPoints G X) y) ^ 2 ≤
      Fintype.card G * ((1 - α) ^ 2 * dist s (metricProjection (MulAction.fixedPoints G X) y) ^ 2 +
        α ^ 2 * dist y (metricProjection (MulAction.fixedPoints G X) y) ^ 2) := by
  set p := metricProjection (MulAction.fixedPoints G X) y with hp
  have cn (g : G) : dist (geodesic s (g • y) α) p ^ 2 ≤
      (1 - α) * dist s p ^ 2 + α * dist y p ^ 2 - α * (1 - α) * dist s (g • y) ^ 2 := by
    have := cn_inequality s (g • y) p hα
    rwa [dist_comm p, dist_comm p s, dist_comm p (g • y), dist_smul_projection] at this
  have total := Finset.sum_le_sum fun g (_ : g ∈ Finset.univ) => cn g
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum] at total
  have drop := mul_le_mul_of_nonneg_left (sum_orbit_variance (G := G) y s) (mul_nonneg hα.1 (sub_nonneg.2 hα.2))
  rw [← hp] at drop
  linarith

def inductiveOrbitMean (y : X) {n : ℕ} (g : Fin (n + 1) → G) : X :=
  inductiveMean (fun k => if h : k < n + 1 then g ⟨k, h⟩ • y else y) n

omit [Fintype G] [IsIsometricSMul G X] in
theorem inductiveOrbitMean_snoc (y : X) {n : ℕ} (g : Fin (n + 1) → G) (a : G) :
    inductiveOrbitMean y (Fin.snoc g a : Fin (n + 2) → G) = geodesic (inductiveOrbitMean y g) (a • y) (1 / (n + 2)) := by
  rw [inductiveOrbitMean, inductiveMean_succ, dite_eq_left (Nat.lt_succ_self _)]
  congr 1
  · refine inductiveMean_congr n fun i hi => ?_
    have lt : i < n + 1 := Nat.lt_succ_of_le hi
    rw [dite_eq_left lt, dite_eq_left (lt.trans (Nat.lt_succ_self _))]
    exact congrArg (· • y) (Fin.snoc_castSucc (α := fun _ => G) a g ⟨i, lt⟩)
  · exact congrArg (· • y) (Fin.snoc_last (α := fun _ => G) a g)

-- Split the sum over words by their last letter using Fin.snocEquiv.
theorem average_orbit_error_sq_le (y : X) (n : ℕ) :
    (∑ g : Fin (n + 1) → G, dist (inductiveOrbitMean y g) (metricProjection (MulAction.fixedPoints G X) y) ^ 2) /
      (Fintype.card G : ℝ) ^ (n + 1) ≤ dist y (metricProjection (MulAction.fixedPoints G X) y) ^ 2 / (n + 1) := by
  have card : (0 : ℝ) < Fintype.card G := Nat.cast_pos.2 Fintype.card_pos
  induction n with
  | zero =>
    have first (g : Fin 1 → G) : inductiveOrbitMean y g = g 0 • y := rfl
    simp [first, dist_smul_projection, card.ne']
  | succ n ih =>
    refine reciprocal_bound_step n ih ?_
    rw [← (Fin.snocEquiv fun _ => G).sum_comp, Fintype.sum_prod_type_right, div_le_iff₀ (by positivity)]
    have step (g : Fin (n + 1) → G) :=
      sum_orbit_geodesic_dist_sq_le (G := G) y (inductiveOrbitMean y g) (mean_weight_mem_unit_interval n)
    simp only [← inductiveOrbitMean_snoc] at step
    refine (Finset.sum_le_sum fun g _ => step g).trans_eq ?_
    simp only [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      Fintype.card_fun, Fintype.card_fin, Nat.cast_pow]
    field_simp
    ring

end Orbit
end HadamardSpace
end RationalAbcReading.Lifts
end

end
