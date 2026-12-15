import RationalAbc.Lifts.MetricCone
import Mathlib.Topology.MetricSpace.Isometry

/-!
# Geodesic convexity and isometric preimages of closed balls

Reading edition of Alpöge–Anonymous–Claude, project 11, `P.M08252` (lines 25–31),
`P.M03765` (lines 18–20, 24–26, 51–53), and `P.M44186` (lines 13–28).

The CAT(0) inequality controls the distance between two geodesics that share
an endpoint. The triangle inequality then gives convexity of distance along
arbitrary pairs of geodesics.

A 1-Lipschitz map that preserves the distance between two endpoints must
preserve the entire geodesic between them. The endpoint distance bounds
characterize each geodesic point uniquely.

These facts imply that the preimage of a closed ball under an isometry is
closed and geodesically convex. A point in the preimage supplies the
nonemptiness witness required by `ClosedConvex`. This is the geometric input
for `preserve_distance_under_projection` in `Integration/Lifts.lean`.
-/

open Set

noncomputable section

namespace RationalAbcReading.Lifts

namespace HadamardSpace

variable {X : Type*} [MetricSpace X] [HadamardSpace X]

-- Project 11 · P.M08252 · lines 25–25
/-- A set is geodesically convex if it contains the entire geodesic segment
between any two of its points. The parameter includes both endpoints. -/
def GeodesicallyConvex (K : Set X) : Prop :=
  ∀ x ∈ K, ∀ y ∈ K, ∀ t ∈ Icc (0 : ℝ) 1, geodesic x y t ∈ K

-- Project 11 · P.M08252 · lines 28–31
/-- A nonempty closed geodesically convex set.

The nonemptiness field supplies a point from which a distance minimization
argument can start. Closedness retains limits, and convexity permits
comparison with intermediate points on geodesics. -/
structure ClosedConvex (K : Set X) : Prop where
  closed : IsClosed K
  convex : GeodesicallyConvex K
  nonempty : K.Nonempty

section DistanceConvexity

-- Helper for Project 11 · P.M03765 · lines 18–20
/-- Geodesics with a common initial point separate at most linearly.

Apply the CN inequality first to the second geodesic and then to the
distance from its final endpoint to the first geodesic. The terms involving
the common initial point cancel. The remaining bound is the square of
`t * dist y z`. -/
private theorem dist_geodesic_common_left_le (x y z : X) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) :
    dist (geodesic x y t) (geodesic x z t) ≤ t * dist y z := by
  refine le_of_sq_le_sq ?_ (mul_nonneg ht.1 dist_nonneg)
  have h₁ := cn_inequality x z (geodesic x y t) ht
  rw [dist_comm (geodesic x y t) x, dist_geodesic_left x y ht,
    dist_comm (geodesic x y t) z] at h₁
  have h₂ := cn_inequality x y z ht
  rw [dist_comm z x, dist_comm z y] at h₂
  have h₃ := mul_le_mul_of_nonneg_left h₂ ht.1
  nlinarith

-- Helper for Project 11 · P.M03765 · lines 18–20
/-- Geodesics with a common final point approach each other at least as
fast as the linear comparison bound predicts.

The two CN inequalities now carry the weight `1 - t` on the initial
endpoints. This weight is nonnegative because `t ≤ 1`. -/
private theorem dist_geodesic_common_right_le (x y z : X) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) :
    dist (geodesic x z t) (geodesic y z t) ≤ (1 - t) * dist x y := by
  have ht' : 0 ≤ 1 - t := sub_nonneg.2 ht.2
  refine le_of_sq_le_sq ?_ (mul_nonneg ht' dist_nonneg)
  have h₁ := cn_inequality y z (geodesic x z t) ht
  rw [dist_geodesic_right x z ht, dist_comm (geodesic x z t) y] at h₁
  have h₂ := cn_inequality x z y ht
  rw [dist_comm y x] at h₂
  have h₃ := mul_le_mul_of_nonneg_left h₂ ht'
  nlinarith

-- Project 11 · P.M03765 · lines 18–20
/-- Distance is convex along two constant-speed CAT(0) geodesics.

Insert the intermediate point `geodesic x' y t`. The first comparison
has a common final endpoint, and the second has a common initial endpoint.
The triangle inequality adds their bounds with weights `1 - t` and `t`. -/
theorem dist_geodesic_le (x y x' y' : X) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) :
    dist (geodesic x y t) (geodesic x' y' t) ≤
      (1 - t) * dist x x' + t * dist y y' := by
  calc
    dist (geodesic x y t) (geodesic x' y' t) ≤
        dist (geodesic x y t) (geodesic x' y t) +
          dist (geodesic x' y t) (geodesic x' y' t) :=
      dist_triangle _ _ _
    _ ≤ (1 - t) * dist x x' + t * dist y y' :=
      add_le_add (dist_geodesic_common_right_le x x' y ht)
        (dist_geodesic_common_left_le x' y y' ht)

end DistanceConvexity

section GeodesicPreservation

variable {Y : Type*} [MetricSpace Y] [HadamardSpace Y]
variable {f : X → Y}

-- Project 11 · P.M03765 · lines 24–26
/-- A 1-Lipschitz map preserves a geodesic when it preserves the distance
between its endpoints.

The Lipschitz bound controls both distances from the image of an intermediate
point to the image endpoints. Endpoint distance preservation gives exactly
the two bounds in `eq_geodesic_of_dist_le`. CAT(0) uniqueness then identifies
the image point. No global isometry assumption is necessary. -/
theorem lipschitz_map_geodesic (hf : LipschitzWith 1 f) {x y : X}
    (h : dist (f x) (f y) = dist x y) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) :
    f (geodesic x y t) = geodesic (f x) (f y) t := by
  apply eq_geodesic_of_dist_le ht
  · calc
      dist (f x) (f (geodesic x y t)) ≤ dist x (geodesic x y t) := by
        simpa using hf.dist_le_mul x (geodesic x y t)
      _ = t * dist (f x) (f y) := by
        rw [dist_geodesic_left x y ht, h]
  · calc
      dist (f (geodesic x y t)) (f y) ≤ dist (geodesic x y t) y := by
        simpa using hf.dist_le_mul (geodesic x y t) y
      _ = (1 - t) * dist (f x) (f y) := by
        rw [dist_geodesic_right x y ht, h]

-- Project 11 · P.M03765 · lines 51–53
/-- An isometry preserves every geodesic with its original parameter.

An isometry is 1-Lipschitz and preserves each endpoint distance. Thus the
local preservation theorem applies to every pair of points, even when the
isometry is not surjective. -/
theorem isometry_map_geodesic (hf : Isometry f) (x y : X) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) :
    f (geodesic x y t) = geodesic (f x) (f y) t :=
  lipschitz_map_geodesic hf.lipschitzWith (hf.dist_eq x y) ht

end GeodesicPreservation

end HadamardSpace

open HadamardSpace

section ConvexBalls

variable {X : Type*} [MetricSpace X] [HadamardSpace X]
variable {Y : Type*} [MetricSpace Y] [HadamardSpace Y]

-- Project 11 · P.M44186 · lines 13–28
/-- The preimage of a closed ball under an isometry is closed,
geodesically convex, and nonempty whenever it contains a point `y`.

Continuity gives closedness. To prove convexity, transport the geodesic
through the isometry and apply the CN inequality in the target space.
Both squared endpoint distances are at most `e ^ 2`. Their weighted average
has the same bound, and the CN correction can only decrease it.

The witness `hy` supplies nonemptiness. It also ensures that the radius
is nonnegative, so the squared distance estimate implies the original
distance bound. The center `r` need not belong to the range of `f`. -/
theorem closedConvex_preimage_ball {f : X → Y} (hf : Isometry f)
    (r : Y) {e : ℝ} {y : X} (hy : dist r (f y) ≤ e) :
    ClosedConvex {v : X | dist r (f v) ≤ e} := by
  refine ⟨isClosed_le (continuous_const.dist hf.continuous) continuous_const,
    ?_, y, hy⟩
  intro a ha b hb t ht
  change dist r (f a) ≤ e at ha
  change dist r (f b) ≤ e at hb
  change dist r (f (geodesic a b t)) ≤ e
  rw [isometry_map_geodesic hf a b ht]
  have he : 0 ≤ e := dist_nonneg.trans hy
  have ht' : 0 ≤ 1 - t := sub_nonneg.2 ht.2
  have ha₂ : dist r (f a) ^ 2 ≤ e ^ 2 :=
    pow_le_pow_left₀ dist_nonneg ha 2
  have hb₂ : dist r (f b) ^ 2 ≤ e ^ 2 :=
    pow_le_pow_left₀ dist_nonneg hb 2
  have hcross : 0 ≤ t * (1 - t) * dist (f a) (f b) ^ 2 :=
    mul_nonneg (mul_nonneg ht.1 ht') (sq_nonneg _)
  have hsq : dist r (geodesic (f a) (f b) t) ^ 2 ≤ e ^ 2 := by
    calc
      dist r (geodesic (f a) (f b) t) ^ 2 ≤
          (1 - t) * dist r (f a) ^ 2 + t * dist r (f b) ^ 2 -
            t * (1 - t) * dist (f a) (f b) ^ 2 :=
        cn_inequality (f a) (f b) r ht
      _ ≤ (1 - t) * dist r (f a) ^ 2 + t * dist r (f b) ^ 2 :=
        sub_le_self _ hcross
      _ ≤ (1 - t) * e ^ 2 + t * e ^ 2 :=
        add_le_add (mul_le_mul_of_nonneg_left ha₂ ht')
          (mul_le_mul_of_nonneg_left hb₂ ht.1)
      _ = e ^ 2 := by ring
  exact le_of_sq_le_sq hsq he

end ConvexBalls

end RationalAbcReading.Lifts
