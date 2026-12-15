import RationalAbc.Lifts.MetricCone
import RationalAbc.Lifts.ConeAlgebra
import Mathlib.Topology.MetricSpace.Lipschitz

/-!
# Geodesic rays and Busemann functions in metric cones

Reading edition of Alpöge–Anonymous–Claude, project 11.

P.M08252 defines the ray and the squared-distance limit. We introduce
the distance-normalized Busemann function here and show that the limit
on a geodesic ray is its negative multiplied by the speed.

For a nonzero radial direction, the Busemann function is the negative
polar pairing divided by the radial norm.
-/

open Filter Topology Set
open scoped NNReal RationalAbcReading.Lifts.MetricCone

noncomputable section

namespace RationalAbcReading.Lifts

namespace HadamardSpace

variable {X : Type*} [MetricSpace X]

-- Project 11 · P.M08252 · lines 35–35
/-- A geodesic ray with constant speed `c`. -/
def IsGeodesicRay (γ : ℝ≥0 → X) (c : ℝ) : Prop :=
  ∀ s t : ℝ≥0, dist (γ s) (γ t) = c * |(s : ℝ) - t|

-- Auxiliary normalization for Project 11 · P.M08252 · lines 36–37
/-- The Busemann function in the distance normalization. -/
def busemann (γ : ℝ≥0 → X) (c : ℝ) (n : X) : ℝ :=
  sInf (Set.range fun t : ℝ≥0 => dist (γ t) n - c * (t : ℝ))

variable {γ : ℝ≥0 → X} {c : ℝ}

namespace IsGeodesicRay

-- Derived from Project 11 · P.M08252 · lines 35–35
theorem dist_zero (h : IsGeodesicRay γ c) (t : ℝ≥0) :
    dist (γ 0) (γ t) = c * (t : ℝ) := by
  have ht : (0 : ℝ) ≤ (t : ℝ) := t.property
  rw [h 0 t, NNReal.coe_zero, zero_sub, abs_neg, abs_of_nonneg ht]

-- Derived from Project 11 · P.M08252 · lines 35–35
theorem speed_nonneg (h : IsGeodesicRay γ c) : 0 ≤ c := by
  have hd : 0 ≤ dist (γ 0) (γ 1) := dist_nonneg
  rw [h.dist_zero, NNReal.coe_one, mul_one] at hd
  exact hd

-- Derived from Project 11 · P.M08252 · lines 35–37
/-- The triangle inequality makes the normalized distance antitone. -/
theorem antitone (h : IsGeodesicRay γ c) (n : X) :
    Antitone (fun t : ℝ≥0 => dist (γ t) n - c * (t : ℝ)) := by
  intro s t hst
  have hst' : (s : ℝ) ≤ (t : ℝ) := hst
  have hd := dist_triangle (γ t) (γ s) n
  rw [h t s, abs_of_nonneg (sub_nonneg.mpr hst')] at hd
  calc
    dist (γ t) n - c * (t : ℝ) ≤
        c * ((t : ℝ) - s) + dist (γ s) n - c * (t : ℝ) :=
      sub_le_sub_right hd _
    _ = dist (γ s) n - c * (s : ℝ) := by ring

-- Derived from Project 11 · P.M08252 · lines 35–37
/-- The distance from the initial point gives a uniform lower bound. -/
theorem lower_bound (h : IsGeodesicRay γ c) (n : X) (t : ℝ≥0) :
    -dist (γ 0) n ≤ dist (γ t) n - c * (t : ℝ) := by
  have hd := dist_triangle (γ 0) n (γ t)
  rw [h.dist_zero, dist_comm n (γ t)] at hd
  apply le_sub_iff_add_le.mpr
  calc
    -dist (γ 0) n + c * (t : ℝ) ≤
        -dist (γ 0) n + (dist (γ 0) n + dist (γ t) n) :=
      add_le_add le_rfl hd
    _ = dist (γ t) n := by ring

-- Derived from Project 11 · P.M08252 · lines 35–37
theorem bddBelow (h : IsGeodesicRay γ c) (n : X) :
    BddBelow (Set.range fun t : ℝ≥0 => dist (γ t) n - c * (t : ℝ)) := by
  refine ⟨-dist (γ 0) n, ?_⟩
  rintro _ ⟨t, rfl⟩
  exact h.lower_bound n t

-- Derived from Project 11 · P.M08252 · lines 35–37
theorem busemann_le (h : IsGeodesicRay γ c) (n : X) (t : ℝ≥0) :
    busemann γ c n ≤ dist (γ t) n - c * (t : ℝ) :=
  csInf_le (h.bddBelow n) ⟨t, rfl⟩

-- Derived from Project 11 · P.M08252 · lines 35–37
theorem neg_dist_le_busemann (h : IsGeodesicRay γ c) (n : X) :
    -dist (γ 0) n ≤ busemann γ c n := by
  unfold busemann
  refine le_csInf (Set.range_nonempty _) ?_
  rintro _ ⟨t, rfl⟩
  exact h.lower_bound n t

-- Derived from Project 11 · P.M08252 · lines 35–37
theorem busemann_le_dist (h : IsGeodesicRay γ c) (n : X) :
    busemann γ c n ≤ dist (γ 0) n := by
  simpa using h.busemann_le n 0

-- Derived from Project 11 · P.M08252 · lines 35–37
/-- The normalized distances converge to their infimum. -/
theorem tendsto_busemann (h : IsGeodesicRay γ c) (n : X) :
    Tendsto (fun t : ℝ≥0 => dist (γ t) n - c * (t : ℝ))
      atTop (𝓝 (busemann γ c n)) := by
  apply tendsto_order.2
  constructor
  · intro a ha
    exact Eventually.of_forall fun t => ha.trans_le (h.busemann_le n t)
  · intro b hb
    have hex : ∃ t : ℝ≥0, dist (γ t) n - c * (t : ℝ) < b := by
      by_contra! hge
      apply (not_le_of_gt hb)
      unfold busemann
      refine le_csInf (Set.range_nonempty _) ?_
      rintro _ ⟨t, rfl⟩
      exact hge t
    obtain ⟨t, ht⟩ := hex
    filter_upwards [eventually_ge_atTop t] with s hs
    exact lt_of_le_of_lt (h.antitone n hs) ht

-- Derived from Project 11 · P.M08252 · lines 35–37
theorem busemann_sub_le_dist (h : IsGeodesicRay γ c) (n m : X) :
    busemann γ c n - busemann γ c m ≤ dist n m := by
  rw [sub_le_iff_le_add, add_comm]
  have hbound : busemann γ c n - dist n m ≤ busemann γ c m := by
    conv_rhs => unfold busemann
    refine le_csInf (Set.range_nonempty _) ?_
    rintro _ ⟨t, rfl⟩
    have hd := dist_triangle (γ t) m n
    rw [dist_comm m n] at hd
    calc
      busemann γ c n - dist n m ≤
          (dist (γ t) n - c * (t : ℝ)) - dist n m :=
        sub_le_sub_right (h.busemann_le n t) _
      _ ≤ (dist (γ t) m + dist n m - c * (t : ℝ)) - dist n m :=
        sub_le_sub_right (sub_le_sub_right hd _) _
      _ = dist (γ t) m - c * (t : ℝ) := by ring
  exact sub_le_iff_le_add.mp hbound

-- Derived from Project 11 · P.M08252 · lines 35–37
theorem abs_busemann_sub_le_dist (h : IsGeodesicRay γ c) (n m : X) :
    |busemann γ c n - busemann γ c m| ≤ dist n m := by
  apply abs_sub_le_iff.mpr
  exact ⟨h.busemann_sub_le_dist n m,
    by simpa only [dist_comm m n] using h.busemann_sub_le_dist m n⟩

-- Derived from Project 11 · P.M08252 · lines 35–37
/-- The Busemann function is 1-Lipschitz in its spatial argument. -/
theorem lipschitzWith_busemann (h : IsGeodesicRay γ c) :
    LipschitzWith 1 (busemann γ c) := by
  apply LipschitzWith.of_dist_le_mul
  intro n m
  simpa only [Real.dist_eq, NNReal.coe_one, one_mul] using
    h.abs_busemann_sub_le_dist n m

-- Derived from Project 11 · P.M08252 · lines 35–37
/-- The Busemann function vanishes at the initial point. -/
theorem busemann_zero (h : IsGeodesicRay γ c) :
    busemann γ c (γ 0) = 0 := by
  apply le_antisymm
  · simpa using h.busemann_le_dist (γ 0)
  · simpa using h.neg_dist_le_busemann (γ 0)

end IsGeodesicRay

-- Derived from Project 11 · P.M08252 · lines 36–37
private theorem tendsto_inv_two_mul_nnreal :
    Tendsto (fun t : ℝ≥0 => (2 * (t : ℝ))⁻¹) atTop (𝓝 0) := by
  have ht : Tendsto (fun t : ℝ≥0 => 2 * (t : ℝ)) atTop atTop := by
    refine tendsto_atTop.2 fun b => ?_
    filter_upwards [eventually_ge_atTop (Real.toNNReal (b / 2))] with t ht
    have hb : b / 2 ≤ (t : ℝ) :=
      (Real.le_coe_toNNReal _).trans (show
        (Real.toNNReal (b / 2) : ℝ) ≤ (t : ℝ) from ht)
    exact (div_le_iff₀' (by norm_num : (0 : ℝ) < 2)).mp hb
  exact tendsto_inv_atTop_zero.comp ht

-- Derived from Project 11 · P.M08252 · lines 36–37
/-- The original squared-distance functional converges to `-c * b`,
where `b` is the distance-normalized Busemann function. -/
theorem IsGeodesicRay.tendsto_sq_dist_quotient
    (h : IsGeodesicRay γ c) (n : X) :
    Tendsto (fun t : ℝ≥0 =>
      (dist (γ 0) (γ t) ^ 2 - dist n (γ t) ^ 2) / (2 * (t : ℝ)))
      atTop (𝓝 (-(c * busemann γ c n))) := by
  have hf := h.tendsto_busemann n
  have hc : Tendsto (fun _ : ℝ≥0 => c) atTop (𝓝 c) :=
    tendsto_const_nhds
  have hl := (hc.mul hf).neg.sub ((hf.pow 2).mul tendsto_inv_two_mul_nnreal)
  rw [mul_zero, sub_zero] at hl
  refine hl.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ≥0)] with t ht
  have ht' : (0 : ℝ) < (t : ℝ) := ht
  change -(c * (dist (γ t) n - c * (t : ℝ))) -
      (dist (γ t) n - c * (t : ℝ)) ^ 2 * (2 * (t : ℝ))⁻¹ =
    (dist (γ 0) (γ t) ^ 2 - dist n (γ t) ^ 2) / (2 * (t : ℝ))
  rw [h.dist_zero, dist_comm n (γ t)]
  field_simp [ht'.ne']; ring

-- Project 11 · P.M08252 · lines 36–37
/-- The archive uses this squared-distance normalization, without a speed
argument. See `IsGeodesicRay.squaredDistanceLimit_eq` for the ray formula. -/
def squaredDistanceLimit (γ : ℝ≥0 → X) (n : X) : ℝ :=
  limUnder atTop fun t : ℝ≥0 => (dist (γ 0) (γ t) ^ 2 - dist n (γ t) ^ 2) / (2 * t)

theorem IsGeodesicRay.squaredDistanceLimit_eq (h : IsGeodesicRay γ c) (n : X) :
    squaredDistanceLimit γ n = -(c * busemann γ c n) :=
  (h.tendsto_sq_dist_quotient n).limUnder_eq

end HadamardSpace

namespace MetricCone

open HadamardSpace

variable {X : Type*} [MetricSpace X] [hc : MetricCone X]

-- Project 11 · P.M70436 · lines 13–16
-- Uses Project 11 · P.M08252 · lines 35–35
/-- Radial scaling traces a geodesic ray with speed `coneNorm x`. -/
theorem isGeodesicRay_smul (x : X) :
    IsGeodesicRay (fun t : ℝ≥0 => t • x) (coneNorm x) := by
  intro s t
  change dist (s • x) (t • x) = coneNorm x * |(s : ℝ) - t|
  rw [mul_comm, coneNorm]
  cases hc
  rename_i hrad
  exact hrad s t x

-- Project 11 · P.M70436 · lines 30–30
/-- The polar pairings of `n` and `n'` with `z` cancel. The name refers
to the pair taken together. Its two individual pairings can be nonzero. -/
def IsConeOrthogonal (n n' z : X) : Prop :=
  coneInner z n + coneInner z n' = 0

variable {n n' z : X}

-- Project 11 · P.M19375 · lines 29–29
theorem IsConeOrthogonal.symm (h : IsConeOrthogonal n n' z) :
    IsConeOrthogonal n' n z := by
  unfold IsConeOrthogonal at h ⊢
  rwa [add_comm]

variable [HadamardSpace X]

-- Project 11 · P.M10674 · lines 28–28
-- Project 11 · P.M10674 · lines 70–73
private theorem coneInner_smul_second (z x : X) (a : ℝ≥0) :
    coneInner z (a • x) = (a : ℝ) * coneInner z x := by
  have hcomm (u v : X) : coneInner u v = coneInner v u := by
    unfold coneInner
    rw [dist_comm u v, add_comm]
  rw [hcomm z (a • x), coneInner_smul_left, hcomm x z]

-- Project 11 · P.M19375 · lines 32–33
-- Project 11 · P.M10674 · lines 70–73
/-- Scaling the test point preserves orthogonality. -/
theorem IsConeOrthogonal.smul_right (h : IsConeOrthogonal n n' z)
    (a : ℝ≥0) : IsConeOrthogonal n n' (a • z) := by
  unfold IsConeOrthogonal at h ⊢
  rw [coneInner_smul_left, coneInner_smul_left, ← mul_add, h, mul_zero]

-- Project 11 · P.M19375 · lines 34–35
-- Project 11 · P.M10674 · lines 70–73
/-- A common scale factor on the pair preserves orthogonality. -/
theorem IsConeOrthogonal.smul_left (h : IsConeOrthogonal n n' z)
    (a : ℝ≥0) : IsConeOrthogonal (a • n) (a • n') z := by
  unfold IsConeOrthogonal at h ⊢
  rw [coneInner_smul_second, coneInner_smul_second, ← mul_add, h, mul_zero]

-- Project 11 · P.M19375 · lines 32–35
-- Project 11 · P.M10674 · lines 46–46
theorem IsConeOrthogonal.smul (h : IsConeOrthogonal n n' z)
    (a b : ℝ≥0) : IsConeOrthogonal (a • n) (a • n') (b • z) :=
  (h.smul_left a).smul_right b

-- Uses Project 11 · P.M08252 · lines 36–37
-- Project 11 · P.M10674 · lines 26–32
-- Project 11 · P.M10674 · lines 70–73
/-- The squared-distance quotient for a radial ray converges to the
polar pairing. -/
theorem tendsto_radial_sq_dist_quotient (x n : X) :
    Tendsto (fun t : ℝ≥0 =>
      (dist ((0 : ℝ≥0) • x) (t • x) ^ 2 - dist n (t • x) ^ 2) /
        (2 * (t : ℝ))) atTop (𝓝 (coneInner n x)) := by
  have hi : Tendsto (fun _ : ℝ≥0 => coneInner n x)
      atTop (𝓝 (coneInner n x)) := tendsto_const_nhds
  have hn : Tendsto (fun _ : ℝ≥0 => coneNorm n ^ 2)
      atTop (𝓝 (coneNorm n ^ 2)) := tendsto_const_nhds
  have hl := hi.sub (hn.mul tendsto_inv_two_mul_nnreal)
  rw [mul_zero, sub_zero] at hl
  refine hl.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ≥0)] with t ht
  have ht' : (0 : ℝ) < (t : ℝ) := ht
  have hd : dist ((0 : ℝ≥0) • x) (t • x) = coneNorm x * (t : ℝ) :=
    (isGeodesicRay_smul x).dist_zero t
  change coneInner n x - coneNorm n ^ 2 * (2 * (t : ℝ))⁻¹ =
    (dist ((0 : ℝ≥0) • x) (t • x) ^ 2 - dist n (t • x) ^ 2) /
      (2 * (t : ℝ))
  rw [hd, dist_sq_eq n (t • x), coneNorm_smul, coneInner_smul_second]
  field_simp [ht'.ne']; ring

-- Uses Project 11 · P.M08252 · lines 35–37
-- Project 11 · P.M10674 · lines 26–32
/-- The radial Busemann identity before division by the speed.
This form also holds at the vertex. -/
theorem coneNorm_mul_busemann_smul (x n : X) :
    coneNorm x * busemann (fun t : ℝ≥0 => t • x) (coneNorm x) n =
      -coneInner n x := by
  have heq := tendsto_nhds_unique
    ((isGeodesicRay_smul x).tendsto_sq_dist_quotient n)
    (tendsto_radial_sq_dist_quotient x n)
  exact neg_eq_iff_eq_neg.mp heq

-- Uses Project 11 · P.M08252 · lines 35–37
-- Project 11 · P.M10674 · lines 23–32
/-- A nonzero radial direction gives the normalized negative polar pairing. -/
theorem busemann_smul {x : X} (hx : x ≠ 0) (n : X) :
    busemann (fun t : ℝ≥0 => t • x) (coneNorm x) n =
      -coneInner n x / coneNorm x := by
  have hx' : 0 < coneNorm x := dist_pos.mpr hx
  apply (eq_div_iff hx'.ne').mpr
  rw [mul_comm]
  exact coneNorm_mul_busemann_smul x n

-- Project 11 · P.M70436 · lines 30–30
-- Uses Project 11 · P.M08252 · lines 35–37
/-- Orthogonal pairs have opposite Busemann values along a nonzero
radial direction. -/
theorem IsConeOrthogonal.busemann_add_eq_zero
    (h : IsConeOrthogonal n n' z) (hz : z ≠ 0) :
    busemann (fun t : ℝ≥0 => t • z) (coneNorm z) n +
      busemann (fun t : ℝ≥0 => t • z) (coneNorm z) n' = 0 := by
  have hcomm (u v : X) : coneInner u v = coneInner v u := by
    unfold coneInner
    rw [dist_comm u v, add_comm]
  unfold IsConeOrthogonal at h
  rw [busemann_smul hz, busemann_smul hz, hcomm n z, hcomm n' z,
    ← add_div, ← neg_add, h, neg_zero, zero_div]

end MetricCone

end RationalAbcReading.Lifts
