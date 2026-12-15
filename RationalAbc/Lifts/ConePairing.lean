import RationalAbc.Lifts.GeodesicEstimates

/-!
# Polar pairing and addition in a Hadamard metric cone

The polar pairing is half the sum of the squared norms minus half the
squared distance. Project 11, P.M50574 proves homogeneity in each
argument. Testing the CAT(0) bound at arbitrarily large multiples of a
point then gives concavity along geodesics. This yields an exact formula
for the squared norm of a geodesic point.

P.M19347 uses that formula at the midpoint. The operation x ⊞₂ y doubles
the midpoint. Pairing with a fixed point is superadditive for this
operation. A flat cone requires equality for all three points in it.
This extra condition gives associativity there. In general the recursive
sum retains the input order and parentheses. Dividing the sum of the
first n + 1 terms by n + 1 gives the corresponding inductive mean.

P.M07101 tests the projection inequality against zero and twice the
projected point. The resulting opposite bounds force an equality of
pairings. The variance inequality gives a similar statement for
barycenters. On a radial ray the squared-distance limit equals the
pairing itself.

P.M10674 exports these laws. The public theorems already proved in
`MetricCone` and `ConeAlgebra` are reused. The separate `ConeProof`
namespace retains the intermediate proofs from the archive.
-/

noncomputable section

/-! ## Scaling and geodesic concavity (P.M50574) -/

section
open Filter Topology
open scoped NNReal
namespace RationalAbcReading.Lifts.MetricCone.ConeProof
open HadamardSpace

section Metric
variable {X : Type*} [MetricSpace X] [MetricCone X]

theorem smul_zero (a : ℝ≥0) : a • (0 : X) = 0 := by
  rw [← zero_smul' (0 : X), ← mul_smul, mul_zero]

theorem coneNorm_nonneg (x : X) : 0 ≤ coneNorm x := dist_nonneg

theorem coneNorm_zero : coneNorm (0 : X) = 0 := dist_self _

theorem coneNorm_smul (a : ℝ≥0) (x : X) : coneNorm (a • x) = a * coneNorm x := by
  rw [coneNorm, coneNorm, ← dist_smul, smul_zero]

theorem coneInner_comm (x y : X) : coneInner x y = coneInner y x := by rw [coneInner, coneInner, dist_comm, add_comm]

theorem coneInner_self (x : X) : coneInner x x = coneNorm x ^ 2 := by simp [coneInner]

theorem coneInner_zero_right (x : X) : coneInner x 0 = 0 := by simp [coneInner, coneNorm]

theorem coneInner_zero_left (x : X) : coneInner 0 x = 0 := by rw [coneInner_comm, coneInner_zero_right]

theorem dist_sq_eq (x y : X) : dist x y ^ 2 = coneNorm x ^ 2 + coneNorm y ^ 2 - 2 * coneInner x y := by rw [coneInner]; ring

theorem eq_of_norm_sq_sum_le_twice_pairing {x y : X} (h : coneNorm x ^ 2 + coneNorm y ^ 2 ≤ 2 * coneInner x y) : x = y := by
  have h₁ : dist x y ^ 2 ≤ 0 := by rw [dist_sq_eq]; linarith
  exact eq_of_dist_eq_zero (pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm h₁ (sq_nonneg _)))

theorem continuous_scale : Continuous fun p : ℝ≥0 × X => p.1 • p.2 := by
  refine continuous_iff_continuousAt.2 fun p => tendsto_iff_dist_tendsto_zero.2 ?_
  have hle : ∀ q : ℝ≥0 × X, dist (q.1 • q.2) (p.1 • p.2) ≤ q.1 * dist q.2 p.2 + |(q.1 : ℝ) - p.1| * dist p.2 0 :=
    fun q => by
      rw [← dist_smul, ← dist_smul_ray]
      exact dist_triangle _ _ _
  refine squeeze_zero (fun _ => dist_nonneg) hle ?_
  have hc : Continuous fun q : ℝ≥0 × X => q.1 * dist q.2 p.2 + |(q.1 : ℝ) - p.1| * dist p.2 0 := by fun_prop
  simpa using hc.tendsto p

theorem coneInner_smul_both (a : ℝ≥0) (x y : X) : coneInner (a • x) (a • y) = a ^ 2 * coneInner x y := by
  rw [coneInner, coneInner, coneNorm_smul, coneNorm_smul, dist_smul]; ring

end Metric

variable {X : Type*} [MetricSpace X] [MetricCone X] [HadamardSpace X]

theorem scale_geodesic (a : ℝ≥0) (x y : X) {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) :
    a • geodesic x y t = geodesic (a • x) (a • y) t := by
  refine eq_geodesic_of_dist_le ht (le_of_eq ?_) (le_of_eq ?_)
  · rw [dist_smul, dist_smul, dist_geodesic_left x y ht]; ring
  · rw [dist_smul, dist_smul, dist_geodesic_right x y ht]; ring

theorem geodesic_ray (x : X) {a b c : ℝ≥0} {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) (hc : (c : ℝ) = (1 - t) * a + t * b) :
    geodesic (a • x) (b • x) t = c • x := by
  refine (eq_geodesic_of_dist_le ht (le_of_eq ?_) (le_of_eq ?_)).symm
  · have : (a : ℝ) - c = t * (a - b) := by rw [hc]; ring
    rw [dist_smul_ray, dist_smul_ray, this, abs_mul, abs_of_nonneg ht.1, mul_assoc]
  · have : (c : ℝ) - b = (1 - t) * (a - b) := by rw [hc]; ring
    rw [dist_smul_ray, dist_smul_ray, this, abs_mul, abs_of_nonneg (sub_nonneg.2 ht.2), mul_assoc]

theorem geodesic_zero_left (x : X) {t : ℝ≥0} (ht : t ≤ 1) : geodesic 0 x t = t • x := by
  have := geodesic_ray x (a := 0) (b := 1) (c := t) (t := t) ⟨t.2, ht⟩ (by simp)
  rwa [zero_smul', one_smul] at this

theorem mul_coneInner_le_smul {a : ℝ≥0} (ha : a ≤ 1) (x y : X) : a * coneInner x y ≤ coneInner (a • x) y := by
  have h := cn_inequality 0 x y (t := a) ⟨a.2, ha⟩
  rw [geodesic_zero_left x ha, dist_comm 0 x, dist_comm y, dist_comm y x] at h
  rw [coneInner, coneInner, coneNorm_smul]
  simp only [coneNorm]
  linarith

theorem coneInner_smul_left_of_le_one {a : ℝ≥0} (ha : a ≤ 1) (x y : X) : coneInner (a • x) y = a * coneInner x y := by
  rcases eq_or_lt_of_le (zero_le (a := a)) with rfl | h0
  · simp [zero_smul', coneInner_zero_left]
  refine le_antisymm (le_of_mul_le_mul_left ?_ (NNReal.coe_pos.2 h0)) (mul_coneInner_le_smul ha x y)
  have h := mul_coneInner_le_smul ha y (a • x)
  rw [coneInner_smul_both, coneInner_comm y, coneInner_comm y] at h
  linarith

theorem coneInner_smul_left (a : ℝ≥0) (x y : X) : coneInner (a • x) y = a * coneInner x y := by
  rcases le_total a 1 with ha | ha
  · exact coneInner_smul_left_of_le_one ha x y
  have h0 : a ≠ 0 := (one_pos.trans_le ha).ne'
  have h := coneInner_smul_left_of_le_one (inv_le_one_of_one_le₀ ha) (a • x) y
  rw [← mul_smul, inv_mul_cancel₀ h0, one_smul] at h
  rw [h, NNReal.coe_inv, mul_inv_cancel_left₀ (NNReal.coe_ne_zero.2 h0)]

theorem coneInner_smul_right (a : ℝ≥0) (x y : X) : coneInner x (a • y) = a * coneInner x y := by
  rw [coneInner_comm, coneInner_smul_left, coneInner_comm]

theorem coneInner_scale_pair (a b : ℝ≥0) (x y : X) : coneInner (a • x) (b • y) = a * b * coneInner x y := by
  rw [coneInner_smul_left, coneInner_smul_right, mul_assoc]

-- A positive slope would contradict the bound at the multiplier (C + 1) / d.
theorem nonpos_of_bounded_multiples {d C : ℝ} (h : ∀ T : ℝ≥0, T * d ≤ C) : d ≤ 0 := by
  by_contra hd
  have hd : 0 < d := not_le.1 hd
  have h0 : 0 ≤ C := by simpa using h 0
  have h₁ : (C + 1) / d * d ≤ C := h ⟨(C + 1) / d, by positivity⟩
  rw [div_mul_cancel₀ _ hd.ne'] at h₁
  linarith

theorem geodesicallyConcave_coneInner (z : X) : GeodesicallyConcave (coneInner z) := fun x y t ht => by
  refine sub_nonpos.1 (nonpos_of_bounded_multiples (C := ((1 - t) * coneNorm x ^ 2 + t * coneNorm y ^ 2 - t * (1 - t) * dist x y ^ 2
    - coneNorm (geodesic x y t) ^ 2) / 2) fun T => ?_)
  have h := cn_inequality x y (T • z) ht
  simp only [dist_sq_eq (T • z), coneInner_smul_left] at h
  linarith

theorem coneNorm_geodesic_sq (x y : X) {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) :
    coneNorm (geodesic x y t) ^ 2 = (1 - t) ^ 2 * coneNorm x ^ 2 + t ^ 2 * coneNorm y ^ 2 + 2 * t * (1 - t) * coneInner x y := by
  have hxy := dist_sq_eq x y
  apply le_antisymm
  · have h := cn_inequality x y 0 ht
    rw [dist_comm 0, dist_comm 0, dist_comm 0, hxy] at h
    simp only [coneNorm] at h ⊢
    linarith
  · have h₁ := geodesicallyConcave_coneInner x x y t ht
    have h₂ := dist_sq_eq x (geodesic x y t)
    rw [dist_geodesic_left x y ht, mul_pow, hxy] at h₂
    rw [coneInner_self] at h₁
    linarith

end RationalAbcReading.Lifts.MetricCone.ConeProof
end

/-! ## Doubled midpoints, sums and flat cones (P.M19347) -/

section
open Filter Topology
open scoped NNReal
namespace RationalAbcReading.Lifts.MetricCone.ConeProof
open HadamardSpace

variable {X : Type*} [MetricSpace X] [MetricCone X] [HadamardSpace X]

theorem half_mem_unit_interval : (1 / 2 : ℝ) ∈ Set.Icc (0:ℝ) 1 := by norm_num

theorem box_comm (x y : X) : x ⊞₂ y = y ⊞₂ x := by rw [box, box, mid_comm]

theorem coneInner_add_le_box (z x y : X) : coneInner z x + coneInner z y ≤ coneInner z (x ⊞₂ y) := by
  have h := geodesicallyConcave_coneInner z x y _ half_mem_unit_interval
  rw [box, coneInner_smul_right, mid, NNReal.coe_ofNat]
  linarith

theorem coneNorm_box_sq (x y : X) : coneNorm (x ⊞₂ y) ^ 2 = coneNorm x ^ 2 + coneNorm y ^ 2 + 2 * coneInner x y := by
  rw [box, coneNorm_smul, mul_pow, mid, coneNorm_geodesic_sq x y half_mem_unit_interval, NNReal.coe_ofNat]; ring

theorem dist_box_le (x y x' y' : X) : dist (x ⊞₂ y) (x' ⊞₂ y') ≤ dist x x' + dist y y' := by
  have h := dist_geodesic_le x y x' y' half_mem_unit_interval
  rw [box, box, dist_smul, mid, mid, NNReal.coe_ofNat]
  linarith

theorem coneInner_self_box (x y : X) : coneInner x (x ⊞₂ y) = coneNorm x ^ 2 + coneInner x y := by
  have h := dist_sq_eq x (geodesic x y (1 / 2))
  rw [dist_geodesic_left x y half_mem_unit_interval, mul_pow, dist_sq_eq x y, coneNorm_geodesic_sq x y half_mem_unit_interval] at h
  rw [box, coneInner_smul_right, mid, NNReal.coe_ofNat]
  linarith

theorem dist_self_box (x y : X) : dist x (x ⊞₂ y) = coneNorm y := by
  rw [← pow_left_inj₀ dist_nonneg (coneNorm_nonneg y) two_ne_zero, dist_sq_eq, coneInner_self_box, coneNorm_box_sq]; ring

theorem coneInner_four_point_bound (x x' y y' : X) : coneInner x y - coneInner x' y - coneInner x y' + coneInner x' y' ≤ dist x x' * dist y y' := by
  have h := reshetnyak_inequality x x' y y'
  simp only [dist_sq_eq] at h
  linarith

theorem continuous_box : Continuous fun p : X × X => p.1 ⊞₂ p.2 := by
  refine (LipschitzWith.of_dist_le_mul (K := 2) fun p q => (dist_box_le _ _ _ _).trans ?_).continuous
  have h₁ : dist p.1 q.1 ≤ dist p q := le_max_left _ _
  have h₂ : dist p.2 q.2 ≤ dist p q := le_max_right _ _
  rw [NNReal.coe_ofNat]
  linarith

theorem eq_box_of_coneNorm_le_of_coneInner {w x y : X} (h : coneNorm w ≤ coneNorm (x ⊞₂ y)) (h' : coneNorm (x ⊞₂ y) ^ 2 ≤ coneInner w x + coneInner w y) : w = x ⊞₂ y := by
  have h₁ := pow_le_pow_left₀ (coneNorm_nonneg w) h 2
  have h₂ := coneInner_add_le_box w x y
  exact eq_of_norm_sq_sum_le_twice_pairing (by linarith)

theorem eq_box_of_coneNorm_sq_le_of_coneInner {w x y : X} (h : coneNorm w ^ 2 ≤ coneNorm (x ⊞₂ y) ^ 2) (h' : coneNorm (x ⊞₂ y) ^ 2 ≤ coneInner w x + coneInner w y) :
    w = x ⊞₂ y := eq_box_of_coneNorm_le_of_coneInner (le_of_sq_le_sq h (coneNorm_nonneg _)) h'

theorem smul_box (a : ℝ≥0) (x y : X) : a • (x ⊞₂ y) = a • x ⊞₂ a • y := by
  rw [box, box, mid, mid, ← scale_geodesic a x y half_mem_unit_interval, ← mul_smul, ← mul_smul, mul_comm]

theorem box_smul_add (a b : ℝ≥0) (x : X) : a • x ⊞₂ b • x = (a + b) • x := by
  rw [box, mid, geodesic_ray x (c := (a + b) / 2) half_mem_unit_interval (by push_cast; ring), ← mul_smul,
    mul_div_cancel₀ _ two_ne_zero]

theorem box_zero (x : X) : x ⊞₂ 0 = x := by
  simpa only [one_smul, zero_smul', add_zero] using box_smul_add 1 0 x

theorem geodesic_eq_box (x y : X) {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) :
    geodesic x y t = (1 - t).toNNReal • x ⊞₂ t.toNNReal • y := by
  have h₁ : ((1 - t).toNNReal : ℝ) = 1 - t := Real.coe_toNNReal _ (sub_nonneg.2 ht.2)
  have h₂ : (t.toNNReal : ℝ) = t := Real.coe_toNNReal _ ht.1
  have hn : coneNorm ((1 - t).toNNReal • x ⊞₂ t.toNNReal • y) ^ 2 =
      (1 - t) ^ 2 * coneNorm x ^ 2 + t ^ 2 * coneNorm y ^ 2 + 2 * t * (1 - t) * coneInner x y := by
    rw [coneNorm_box_sq, coneNorm_smul, coneNorm_smul, coneInner_scale_pair, h₁, h₂]; ring
  refine eq_box_of_coneNorm_sq_le_of_coneInner (by rw [hn, coneNorm_geodesic_sq x y ht]) ?_
  have hx := mul_le_mul_of_nonneg_left (geodesicallyConcave_coneInner x x y t ht) (sub_nonneg.2 ht.2)
  have hy := mul_le_mul_of_nonneg_left (geodesicallyConcave_coneInner y x y t ht) ht.1
  rw [coneInner_self] at hx hy
  rw [coneInner_comm y x] at hy
  rw [hn, coneInner_smul_right, coneInner_smul_right, h₁, h₂, coneInner_comm (geodesic x y t) x, coneInner_comm (geodesic x y t) y]
  linarith

theorem coneInner_translate (V x : X) (s : ℝ≥0) : coneInner V (x ⊞₂ s • V) = coneInner V x + s * coneNorm V ^ 2 := by
  rcases eq_or_ne s 0 with rfl | hs
  · simp [zero_smul']
  have h := coneInner_self_box (s • V) x
  rw [box_comm, coneInner_smul_left, coneInner_smul_left, coneNorm_smul] at h
  refine mul_left_cancel₀ (NNReal.coe_ne_zero.2 hs) ?_
  rw [h]; ring

-- These translations are in the same direction V. No general associativity is used.
theorem translate_twice (V x : X) (s r : ℝ≥0) : x ⊞₂ s • V ⊞₂ r • V = x ⊞₂ (s + r) • V := by
  have hn : coneNorm (x ⊞₂ (s + r) • V) ^ 2 = coneNorm x ^ 2 + (s + r) ^ 2 * coneNorm V ^ 2 + 2 * (s + r) * coneInner V x := by
    rw [coneNorm_box_sq, coneNorm_smul, coneInner_smul_right, coneInner_comm x, NNReal.coe_add]; ring
  refine eq_box_of_coneNorm_sq_le_of_coneInner (le_of_eq ?_) ?_
  · rw [hn, coneNorm_box_sq, coneNorm_box_sq, coneNorm_smul, coneNorm_smul, coneInner_smul_right, coneInner_smul_right, coneInner_comm _ V, coneInner_comm _ V,
      coneInner_translate]
    ring
  · have hx := coneInner_add_le_box x (x ⊞₂ s • V) (r • V)
    rw [coneInner_self_box, coneInner_smul_right, coneInner_smul_right, coneInner_comm x V] at hx
    rw [hn, coneInner_smul_right, coneInner_comm (_ ⊞₂ _) x, coneInner_comm (_ ⊞₂ _) V, coneInner_translate, coneInner_translate, NNReal.coe_add]
    linarith

theorem antitone_dist_translate (V x y : X) : Antitone fun t : ℝ≥0 => dist (x ⊞₂ t • V) (y ⊞₂ t • V) := fun s t hst => by
  obtain ⟨r, rfl⟩ := exists_add_of_le hst
  simpa only [translate_twice, dist_self, add_zero] using dist_box_le (x ⊞₂ s • V) (r • V) (y ⊞₂ s • V) (r • V)

theorem sum_coneInner_le_partialBoxSum (z : X) (x : ℕ → X) (n : ℕ) : ∑ i ∈ Finset.range n, coneInner z (x i) ≤ coneInner z (partialBoxSum x n) := by
  induction n with
  | zero => simp [partialBoxSum, coneInner_zero_right]
  | succ n ih =>
    rw [Finset.sum_range_succ, partialBoxSum]
    exact (add_le_add_left ih _).trans (coneInner_add_le_box _ _ _)

theorem inductiveMean_eq_scaled_partialBoxSum (x : ℕ → X) (n : ℕ) : inductiveMean x n = ((n : ℝ≥0) + 1)⁻¹ • partialBoxSum x (n + 1) := by
  induction n with
  | zero => simp [inductiveMean, partialBoxSum, box_comm (0 : X)]
  | succ n ih =>
    have hn : (0 : ℝ) < n + 2 := by positivity
    have ht : (1 / (n + 2) : ℝ) ∈ Set.Icc (0:ℝ) 1 :=
      ⟨by positivity, (div_le_one hn).2 (by linarith [Nat.cast_nonneg (α := ℝ) n])⟩
    have h₁ : (1 - 1 / (n + 2) : ℝ).toNNReal * ((n : ℝ≥0) + 1)⁻¹ = (((n + 1 : ℕ) : ℝ≥0) + 1)⁻¹ := by
      ext
      rw [NNReal.coe_mul, Real.coe_toNNReal _ (sub_nonneg.2 ht.2)]
      push_cast
      field_simp
      ring
    have h₂ : (1 / (n + 2) : ℝ).toNNReal = (((n + 1 : ℕ) : ℝ≥0) + 1)⁻¹ := by
      ext
      rw [Real.coe_toNNReal _ ht.1]
      push_cast
      rw [one_div, add_assoc, one_add_one_eq_two]
    rw [inductiveMean, geodesic_eq_box _ _ ht, ih, ← mul_smul, h₁, h₂, ← smul_box, partialBoxSum.eq_2 x (n + 1)]

section Flat
variable {K : Set X} {x y z : X}

-- The box closure field puts the intermediate sums in the flat cone.
theorem box_assoc_of_flat (h : FlatCone K) (hx : x ∈ K) (hy : y ∈ K) (hz : z ∈ K) : x ⊞₂ y ⊞₂ z = x ⊞₂ (y ⊞₂ z) := by
  have hxy := h.box x hx y hy
  have hn : coneNorm (x ⊞₂ y ⊞₂ z) ^ 2 = coneNorm (x ⊞₂ (y ⊞₂ z)) ^ 2 := by
    rw [coneNorm_box_sq, coneNorm_box_sq, coneNorm_box_sq, coneNorm_box_sq, coneInner_comm _ z, h.add x hx y hy z hz, h.add y hy z hz x hx,
      coneInner_comm z x, coneInner_comm z y]
    ring
  refine eq_box_of_coneNorm_sq_le_of_coneInner hn.le (le_of_eq ?_)
  have hw := h.box _ hxy z hz
  rw [← hn, h.add y hy z hz _ hw, ← add_assoc, ← h.add x hx y hy _ hw, ← h.add _ hxy z hz _ hw, coneInner_self]

end Flat

end RationalAbcReading.Lifts.MetricCone.ConeProof
end

/-! ## Projecting and averaging on a cone (P.M07101) -/

section
open Filter Topology
open scoped NNReal
namespace RationalAbcReading.Lifts.MetricCone.ConeProof
open HadamardSpace

variable {X : Type*} [MetricSpace X] [MetricCone X] [HadamardSpace X]

theorem projection_pairing {K : Set X} (h : ClosedConvex K) (hs : ∀ (a : ℝ≥0), ∀ x ∈ K, a • x ∈ K) (z : X) :
    coneInner z (metricProjection K z) = coneNorm (metricProjection K z) ^ 2 ∧ ∀ u ∈ K, coneInner z u ≤ coneInner (metricProjection K z) u := by
  have key : ∀ u ∈ K, coneNorm (metricProjection K z) ^ 2 + coneInner z u ≤ coneInner z (metricProjection K z) + coneInner (metricProjection K z) u := fun u hu => by
    have := (metricProjection_spec h z).2 u hu
    simp only [dist_sq_eq] at this
    linarith
  have h₀ := key _ (hs 0 _ (metricProjection_mem h z))
  have h₂ := key _ (hs 2 _ (metricProjection_mem h z))
  simp only [coneInner_smul_right, coneInner_self, NNReal.coe_zero, NNReal.coe_ofNat] at h₀ h₂
  exact ⟨by linarith, fun u hu => by linarith [key u hu]⟩

omit [HadamardSpace X] in
theorem sum_weighted_dist_sq {ι : Type*} (s : Finset ι) (w : ι → ℝ) (x : ι → X) (h1 : ∑ i ∈ s, w i = 1) (u : X) :
    ∑ i ∈ s, w i * dist u (x i) ^ 2 =
      coneNorm u ^ 2 + ∑ i ∈ s, w i * coneNorm (x i) ^ 2 - 2 * ∑ i ∈ s, w i * coneInner (x i) u := by
  rw [← one_mul (coneNorm u ^ 2), ← h1, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib,
    ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ => by rw [dist_sq_eq, coneInner_comm]; ring

theorem barycenter_pairing [Nonempty X] {ι : Type*} (s : Finset ι) (w : ι → ℝ) (x : ι → X) (h0 : ∀ i ∈ s, 0 ≤ w i)
    (h1 : ∑ i ∈ s, w i = 1) : (∀ u, ∑ i ∈ s, w i * coneInner (x i) u ≤ coneInner (barycenter s w x) u) ∧
      ∑ i ∈ s, w i * coneInner (x i) (barycenter s w x) = coneNorm (barycenter s w x) ^ 2 := by
  have key : ∀ u, coneNorm (barycenter s w x) ^ 2 + ∑ i ∈ s, w i * coneInner (x i) u ≤
      ∑ i ∈ s, w i * coneInner (x i) (barycenter s w x) + coneInner (barycenter s w x) u := fun u => by
    have := variance_inequality s w x h0 h1 u
    rw [sum_weighted_dist_sq s w x h1, sum_weighted_dist_sq s w x h1, dist_sq_eq, coneInner_comm u] at this
    linarith
  have hsum : ∀ a : ℝ≥0, ∑ i ∈ s, w i * coneInner (x i) (a • barycenter s w x) = a * ∑ i ∈ s, w i * coneInner (x i) (barycenter s w x) :=
    fun a => by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by rw [coneInner_smul_right]; ring
  have h₀ := key ((0 : ℝ≥0) • barycenter s w x)
  have h₂ := key ((2 : ℝ≥0) • barycenter s w x)
  rw [hsum, coneInner_smul_right, coneInner_self] at h₀ h₂
  rw [NNReal.coe_zero] at h₀
  rw [NNReal.coe_ofNat] at h₂
  exact ⟨fun u => by linarith [key u], by linarith⟩

theorem squaredDistanceLimit_radial (x n : X) : squaredDistanceLimit (fun t : ℝ≥0 => t • x) n = coneInner x n := by
  refine Tendsto.limUnder_eq ?_
  have h₁ : Tendsto (fun t : ℝ≥0 => coneInner x n - coneNorm n ^ 2 / 2 / (t : ℝ)) atTop (𝓝 (coneInner x n - 0)) :=
    tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop (NNReal.tendsto_coe_atTop.2 tendsto_id))
  rw [sub_zero] at h₁
  refine h₁.congr' ((eventually_gt_atTop 0).mono fun t ht => ?_)
  have ht' : (t : ℝ) ≠ 0 := NNReal.coe_ne_zero.2 ht.ne'
  simp only [dist_sq_eq, zero_smul', coneNorm_zero, coneInner_zero_left, coneInner_smul_right, coneInner_comm n x]
  field_simp
  ring

end RationalAbcReading.Lifts.MetricCone.ConeProof
end

/-! ## Public cone laws (P.M10674) -/

section
open Filter Topology
open scoped NNReal ENNReal BigOperators
namespace RationalAbcReading.Lifts
universe u

namespace MetricCone
variable {X : Type*} [MetricSpace X] [MetricCone X] [HadamardSpace X]
section Metric

omit [HadamardSpace X]

theorem dist_scale (a : ℝ≥0) (x y : X) : dist (a • x) (a • y) = a * dist x y := dist_smul a x y

@[simp] theorem zero_scale (x : X) : (0 : ℝ≥0) • x = 0 := zero_smul' x

theorem coneNorm_eq_zero {x : X} : coneNorm x = 0 ↔ x = 0 := dist_eq_zero

theorem abs_coneInner_le (x y : X) : |coneInner x y| ≤ coneNorm x * coneNorm y := by
  have h₁ : dist x y ≤ coneNorm x + coneNorm y := dist_triangle_right x y 0
  have h₂ : |coneNorm x - coneNorm y| ≤ dist x y := abs_dist_sub_le x y 0
  have h₃ := sq_le_sq' (by linarith [dist_nonneg (x := x) (y := y), coneNorm_nonneg x, coneNorm_nonneg y]) h₁
  have h₄ := sq_le_sq' (by linarith [dist_nonneg (x := x) (y := y), abs_nonneg (coneNorm x - coneNorm y)]) h₂
  rw [sq_abs] at h₄
  rw [coneInner, abs_le]
  constructor <;> nlinarith

theorem continuous_coneInner : Continuous fun p : X × X => coneInner p.1 p.2 := by unfold coneInner coneNorm; fun_prop

theorem continuous_scale : Continuous fun p : ℝ≥0 × X => p.1 • p.2 := ConeProof.continuous_scale

theorem isometry_coneInner {Y : Type*} [MetricSpace Y] [MetricCone Y] {f : X → Y} (hf : Isometry f) (h0 : f 0 = 0) (x y : X) :
    coneInner (f x) (f y) = coneInner x y := by simp only [coneInner, coneNorm, ← h0, hf.dist_eq]

end Metric
theorem coneInner_scale_pair (a b : ℝ≥0) (x y : X) : coneInner (a • x) (b • y) = a * b * coneInner x y := ConeProof.coneInner_scale_pair a b x y

theorem coneInner_four_point_bound (x x' y y' : X) : coneInner x y - coneInner x' y - coneInner x y' + coneInner x' y' ≤ dist x x' * dist y y' := ConeProof.coneInner_four_point_bound x x' y y'

theorem scale_geodesic (a : ℝ≥0) (x y : X) {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) :
    a • HadamardSpace.geodesic x y t = HadamardSpace.geodesic (a • x) (a • y) t := ConeProof.scale_geodesic a x y ht

theorem coneInner_sub_le (x y y' : X) : coneInner x y - coneInner x y' ≤ coneNorm x * dist y y' := by
  have := coneInner_four_point_bound x 0 y y'
  rwa [coneInner_zero_left, coneInner_zero_left, sub_zero, add_zero] at this

theorem abs_coneInner_sub_le (x y y' : X) : |coneInner x y - coneInner x y'| ≤ coneNorm x * dist y y' :=
  abs_sub_le_iff.2 ⟨coneInner_sub_le x y y', dist_comm y y' ▸ coneInner_sub_le x y' y⟩

theorem geodesicallyConcave_coneInner (z : X) : HadamardSpace.GeodesicallyConcave (coneInner z) := ConeProof.geodesicallyConcave_coneInner z

theorem continuous_box : Continuous fun p : X × X => p.1 ⊞₂ p.2 := ConeProof.continuous_box

theorem map_box_of_preserved_distance {Y : Type*} [MetricSpace Y] [MetricCone Y] [HadamardSpace Y] {f : X → Y} (hf : LipschitzWith 1 f)
    (hs : ∀ (a : ℝ≥0) x, f (a • x) = a • f x) {x y : X} (h : dist (f x) (f y) = dist x y) :
    f (x ⊞₂ y) = f x ⊞₂ f y := by
  rw [box, hs, HadamardSpace.mid, HadamardSpace.lipschitz_map_geodesic hf h (by norm_num)]; rfl

theorem geodesicallyConvex_of_scale_box {K : Set X} (hs : ∀ (a : ℝ≥0), ∀ x ∈ K, a • x ∈ K) (hb : ∀ x ∈ K, ∀ y ∈ K, x ⊞₂ y ∈ K) :
    HadamardSpace.GeodesicallyConvex K := fun x hx y hy t ht => by
  rw [geodesic_eq_box x y ht]; exact hb _ (hs _ _ hx) _ (hs _ _ hy)

theorem box_mem_of_convex_scale {K : Set X} (h : HadamardSpace.GeodesicallyConvex K) (hs : ∀ (a : ℝ≥0), ∀ x ∈ K, a • x ∈ K) {x y : X}
    (hx : x ∈ K) (hy : y ∈ K) : x ⊞₂ y ∈ K := hs _ _ (h x hx y hy _ (by norm_num))

theorem projection_pairing {K : Set X} (h : HadamardSpace.ClosedConvex K) (hs : ∀ (a : ℝ≥0), ∀ x ∈ K, a • x ∈ K) (z : X) :
    coneInner z (HadamardSpace.metricProjection K z) = coneNorm (HadamardSpace.metricProjection K z) ^ 2 ∧ ∀ u ∈ K, coneInner z u ≤ coneInner (HadamardSpace.metricProjection K z) u :=
  ConeProof.projection_pairing h hs z

theorem barycenter_pairing [Nonempty X] {ι : Type*} (s : Finset ι) (w : ι → ℝ) (x : ι → X) (h0 : ∀ i ∈ s, 0 ≤ w i)
    (h1 : ∑ i ∈ s, w i = 1) : (∀ u, ∑ i ∈ s, w i * coneInner (x i) u ≤ coneInner (HadamardSpace.barycenter s w x) u) ∧
      ∑ i ∈ s, w i * coneInner (x i) (HadamardSpace.barycenter s w x) = coneNorm (HadamardSpace.barycenter s w x) ^ 2 := ConeProof.barycenter_pairing s w x h0 h1

theorem inductiveMean_eq_scaled_partialBoxSum (x : ℕ → X) (n : ℕ) : HadamardSpace.inductiveMean x n = ((n : ℝ≥0) + 1)⁻¹ • partialBoxSum x (n + 1) :=
  ConeProof.inductiveMean_eq_scaled_partialBoxSum x n

theorem sum_coneInner_le_partialBoxSum (z : X) (x : ℕ → X) (n : ℕ) : ∑ i ∈ Finset.range n, coneInner z (x i) ≤ coneInner z (partialBoxSum x n) :=
  ConeProof.sum_coneInner_le_partialBoxSum z x n

theorem antitone_dist_translate (V x y : X) : Antitone fun t : ℝ≥0 => dist (x ⊞₂ t • V) (y ⊞₂ t • V) :=
  ConeProof.antitone_dist_translate V x y

theorem radial_ray (x : X) : HadamardSpace.IsGeodesicRay (fun t : ℝ≥0 => t • x) (coneNorm x) := fun s t => by
  rw [dist_smul_ray, mul_comm]; rfl

theorem squaredDistanceLimit_radial (x n : X) : HadamardSpace.squaredDistanceLimit (fun t : ℝ≥0 => t • x) n = coneInner x n := ConeProof.squaredDistanceLimit_radial x n

-- Restore the public simp attributes from P.M10674, lines 21, 24 and 30–31.
attribute [simp] smul_zero coneNorm_zero coneInner_zero_right coneInner_zero_left

end MetricCone

end RationalAbcReading.Lifts
end

end
