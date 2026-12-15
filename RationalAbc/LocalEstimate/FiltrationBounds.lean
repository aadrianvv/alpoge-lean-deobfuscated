import RationalAbc.LocalEstimate.FiltrationApproximation

/-!
# Step constraints, sampling errors and first moments

P.M47387 turns the joint-measure distance formula into a bound on the
relative value of two steps separated by a level shift. This controls
the limit of filtrations whose steps stay in a fixed closed sublattice.

P.M00188 compares an integral to the sum at the right endpoints of
mesh intervals. The variation terms telescope and the per-interval
errors add. For a filtration, the value of the step is antitone and
plays the role of the function controlling variation.

P.M81629 uses relative estimates to pass inequalities to limits.
On an ordered pair of filtrations with levels in [−R,R], squared
distance is bounded by 2R times the difference of first moments.
The last argument shows how an integrated pairing inequality forces
the reverse of a given stepwise inequality at every level.

Reading edition of Alpöge–Anonymous–Claude, project 11.
-/

noncomputable section
namespace RationalAbcReading.LocalGeometry
open RationalAbcReading.Lifts

-- Project 11 · P.M47387
section
open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
namespace LinearSystems

structure ClosedStepFamily {L : Type*} [CompleteValuedLattice L] (𝒟 : Set L) : Prop where
  top : ⊤ ∈ 𝒟
  bot : ⊥ ∈ 𝒟
  sup : ∀ a ∈ 𝒟, ∀ b ∈ 𝒟, a ⊔ b ∈ 𝒟
  inf : ∀ a ∈ 𝒟, ∀ b ∈ 𝒟, a ⊓ b ∈ 𝒟
  lim : ∀ a, (∀ ε > 0, ∃ b ∈ 𝒟, ValuedLattice.latticeDistance a b < ε) → a ∈ 𝒟

namespace LatticeFiltration
open MetricCone ValuedLattice
variable {L : Type*} [CompleteValuedLattice L]

theorem jointMeasure_mixed_tails (x y : LatticeFiltration L) (a b : ℝ) :
    (jointMeasure x y).real (Ici a ×ˢ Iio b) = rel (x.step a) (y.step b) := by
  have h := measureReal_union (μ := jointMeasure x y) (s₁ := Ici a ×ˢ Iio b) (s₂ := Ici a ×ˢ Ici b)
    (disjoint_prod.2 (.inr (Iio_disjoint_Ici le_rfl))) (measurableSet_Ici.prod measurableSet_Ici)
  rw [← prod_union, Iio_union_Ici, jointMeasure_Ici_prod_univ, jointMeasure_Ici_prod_Ici] at h
  rw [rel, h, add_sub_cancel_right]

-- Project 11 · P.M47387 · lines 30–39
-- A point in this rectangle has coordinate gap at least r.
theorem sq_shift_mul_rel_le_dist_sq (x y : LatticeFiltration L) (a : ℝ) {r : ℝ} (hr : 0 < r) :
    r ^ 2 * rel (x.step a) (y.step (a - r)) ≤ dist x y ^ 2 := by
  have int : Integrable (fun p : ℝ × ℝ => (p.1 - p.2) ^ 2) (jointMeasure x y) :=
    ((memLp_fst_jointMeasure x y).sub (memLp_snd_jointMeasure x y)).integrable_sq
  rw [← jointMeasure_mixed_tails, dist_sq_eq_joint_integral]
  refine le_trans (mul_le_mul_of_nonneg_left (measureReal_mono fun p hp => ?_) (sq_nonneg r))
    (mul_meas_ge_le_integral_of_nonneg (.of_forall fun p => sq_nonneg _) int (r ^ 2))
  have h₁ : a ≤ p.1 := hp.1
  have h₂ : p.2 < a - r := hp.2
  exact pow_le_pow_left₀ hr.le (by linarith) 2

theorem exists_step_left_val_lt (x : LatticeFiltration L) (a : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ b < a, val (x.step b) < val (x.step a) + ε := by
  have dir : Directed (· ≥ ·) fun b : Iio a => x.step b := fun b c =>
    ⟨max b c, x.anti (le_max_left b c), x.anti (le_max_right b c)⟩
  have hGreatestLowerBound := CompleteValuedLattice.isGLB_val_iInf dir
  rw [iInf_subtype'', ← x.left a] at hGreatestLowerBound
  obtain ⟨_, ⟨b, rfl⟩, -, hb⟩ := hGreatestLowerBound.exists_between (lt_add_of_pos_right _ hε)
  exact ⟨b, b.2, hb⟩
end LatticeFiltration

namespace ClosedStepFamily
open MetricCone ValuedLattice LatticeFiltration
variable {L : Type*} [CompleteValuedLattice L] {𝒟 : Set L} (h : ClosedStepFamily 𝒟)
include h

theorem iSup_mem {ι : Type*} {a : ι → L} (ha : ∀ i, a i ∈ 𝒟) : ⨆ i, a i ∈ 𝒟 := h.lim _ fun ε hε => by
  obtain ⟨s, hs⟩ := CompleteValuedLattice.exists_finset_val_iSup_lt a hε
  refine ⟨s.sup a, Finset.sup_induction h.bot h.sup fun i _ => ha i, ?_⟩
  rw [valDist_comm, valDist_of_le (Finset.sup_le fun i _ => le_iSup a i)]
  linarith

theorem iInf_mem {ι : Type*} {a : ι → L} (ha : ∀ i, a i ∈ 𝒟) : ⨅ i, a i ∈ 𝒟 := h.lim _ fun ε hε => by
  obtain ⟨s, hs⟩ := CompleteValuedLattice.exists_finset_val_iInf_lt a hε
  refine ⟨s.inf a, Finset.inf_induction h.top h.inf fun i _ => ha i, ?_⟩
  rw [valDist_of_le (Finset.le_inf fun i _ => iInf_le a i)]
  linarith

theorem step_zero (t : ℝ) : (0 : LatticeFiltration L).step t ∈ 𝒟 := by
  rw [LatticeFiltration.step_zero]
  split_ifs
  exacts [h.top, h.bot]

theorem step_smul_mem (c : ℝ≥0) {x : LatticeFiltration L} (hx : ∀ t, x.step t ∈ 𝒟) (t : ℝ) : (c • x).step t ∈ 𝒟 := by
  rcases eq_or_ne c 0 with rfl | hc
  · rw [MetricCone.zero_smul']; exact h.step_zero t
  · rw [LatticeFiltration.step_smul_of_ne_zero hc]; exact hx _

theorem step_box {x y : LatticeFiltration L} (hx : ∀ t, x.step t ∈ 𝒟) (hy : ∀ t, y.step t ∈ 𝒟) (t : ℝ) :
    (x ⊞₂ y).step t ∈ 𝒟 := by
  rw [LatticeFiltration.step_box, ← iInf_subtype'']
  exact h.iInf_mem fun c => h.iSup_mem fun a => h.inf _ (hx _) _ (hy _)

-- Project 11 · P.M47387 · lines 83–100
-- Choose a nearby step on the left before choosing the approximant.
theorem isClosed_step_constraint : IsClosed {y : LatticeFiltration L | ∀ t, y.step t ∈ 𝒟} := by
  refine isClosed_of_closure_subset fun y hy t => h.lim _ fun ε hε => ?_
  obtain ⟨b, hb, smallLeft⟩ := exists_step_left_val_lt y t (half_pos hε)
  obtain ⟨r, hr, rfl⟩ : ∃ r > 0, b = t - r - r := ⟨(t - b) / 2, by linarith, by ring⟩
  obtain ⟨z, hz, hd⟩ := Metric.mem_closure_iff.1 hy (r * √(ε / 4)) (by positivity)
  have hsq : dist y z ^ 2 < r ^ 2 * (ε / 4) := by
    have := pow_lt_pow_left₀ hd dist_nonneg two_ne_zero
    rwa [mul_pow, Real.sq_sqrt (by positivity)] at this
  have h₁ : rel (y.step t) (z.step (t - r)) < ε / 4 :=
    lt_of_mul_lt_mul_left ((sq_shift_mul_rel_le_dist_sq y z t hr).trans_lt hsq) (sq_nonneg r)
  have h₂ : rel (z.step (t - r)) (y.step (t - r - r)) < ε / 4 :=
    lt_of_mul_lt_mul_left ((sq_shift_mul_rel_le_dist_sq z y _ hr).trans_lt (dist_comm y z ▸ hsq)) (sq_nonneg r)
  have h₃ : rel (y.step (t - r - r)) (y.step t) < ε / 2 := by
    rw [rel, inf_eq_right.2 (y.anti hb.le)]
    linarith
  refine ⟨z.step (t - r), hz _, ?_⟩
  rw [distance_eq_sum]
  linarith [rel_triangle (z.step (t - r)) (y.step (t - r - r)) (y.step t)]
end ClosedStepFamily

end LinearSystems
end

-- Project 11 · P.M00188
section
open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
namespace LinearSystems

theorem sum_Ioc_succ (f : ℤ → ℝ) (m : ℤ) (N : ℕ) :
    ∑ i ∈ Finset.Ioc m (m + (N + 1 : ℕ)), f i = ∑ i ∈ Finset.Ioc m (m + N), f i + f (m + N + 1) := by
  have : Finset.Ioc m (m + (N + 1 : ℕ)) = insert (m + N + 1) (Finset.Ioc m (m + N)) := by
    ext i
    simp only [Finset.mem_Ioc, Finset.mem_insert]
    omega
  rw [this, Finset.sum_insert (by simp), add_comm]

theorem sum_Ioc_differences (f : ℤ → ℝ) (m : ℤ) (N : ℕ) :
    ∑ i ∈ Finset.Ioc m (m + N), (f i - f (i + 1)) = f (m + 1) - f (m + N + 1) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [sum_Ioc_succ, ih]
    push_cast
    ring_nf

-- Project 11 · P.M00188 · lines 29–54
theorem grid_integration_error {g h : ℝ → ℝ} {φ ε δ : ℝ} (hδ : 0 < δ) (hφ : 0 ≤ φ)
    (int : ∀ a b, IntervalIntegrable g volume a b) (anti : Antitone h)
    (hValueDifference : ∀ a b, a ≤ b → |g a - g b| ≤ φ * (h a - h b) + ε) (m : ℤ) (N : ℕ) :
    |(∫ a in (m * δ)..((m + N) * δ), g a) - δ * ∑ i ∈ Finset.Ioc m (m + N), g (i * δ)| ≤
      δ * (φ * (h (m * δ) - h ((m + N) * δ)) + N * ε) := by
  induction N with
  | zero => simp
  | succ N ih =>
    set a : ℝ := (m + N) * δ with ha
    have e : ((m : ℝ) + (N + 1 : ℕ)) * δ = a + δ := by push_cast; ring
    have e' : ((m + N + 1 : ℤ) : ℝ) * δ = a + δ := by push_cast; ring
    have last : |(∫ s in a..(a + δ), g s) - δ * g (a + δ)| ≤ δ * (φ * (h a - h (a + δ)) + ε) := by
      have : (∫ s in a..(a + δ), g s) - δ * g (a + δ) = ∫ s in a..(a + δ), (g s - g (a + δ)) := by
        rw [intervalIntegral.integral_sub (int _ _) intervalIntegrable_const, intervalIntegral.integral_const]
        simp
      rw [this]
      have bound := intervalIntegral.norm_integral_le_of_norm_le_const (a := a) (b := a + δ)
        (f := fun s => g s - g (a + δ)) (C := φ * (h a - h (a + δ)) + ε) fun s hs => by
          rw [uIoc_of_le (by linarith)] at hs
          have := mul_le_mul_of_nonneg_left (anti hs.1.le) hφ
          exact (hValueDifference s _ hs.2).trans (by linarith)
      rwa [add_sub_cancel_left, abs_of_pos hδ, mul_comm] at bound
    rw [sum_Ioc_succ, e, e', ← intervalIntegral.integral_add_adjacent_intervals (int _ a) (int a _)]
    have := abs_add_le _ _ |>.trans (add_le_add ih last)
    convert this using 2
    · ring
    · push_cast; ring

namespace LatticeFiltration
open MetricCone ValuedLattice
variable {L : Type*} [CompleteValuedLattice L]

theorem BoundedLevels.mono {x : LatticeFiltration L} {R R' : ℝ} (h : BoundedLevels x R) (le : R ≤ R') : BoundedLevels x R' :=
  ⟨fun a ha => h.low a (by linarith), fun a ha => h.high a (by linarith)⟩

theorem BoundedLevels.smul {x : LatticeFiltration L} {R : ℝ} (h : BoundedLevels x R) (ξ : ℝ≥0) : BoundedLevels (ξ • x) (ξ * R) := by
  rcases eq_or_ne ξ 0 with rfl | hξ
  · rw [MetricCone.zero_smul', NNReal.coe_zero, zero_mul]
    exact ⟨fun a ha => step_const_of_le (by simpa using ha), fun a ha => step_const_of_lt ha⟩
  · have hpos : (0 : ℝ) < ξ := NNReal.coe_pos.2 (pos_iff_ne_zero.2 hξ)
    refine ⟨fun a ha => ?_, fun a ha => ?_⟩ <;> rw [step_smul_of_ne_zero hξ]
    · exact h.low _ (by rw [div_le_iff₀ hpos]; linarith)
    · exact h.high _ (by rw [gt_iff_lt, lt_div_iff₀ hpos]; linarith)

theorem BoundedLevels.truncate_eq {x : LatticeFiltration L} {R : ℝ≥0} (h : BoundedLevels x R) : x.truncate R = x := by
  ext a
  rw [step_truncate]
  split_ifs with h₁ h₂
  exacts [(h.low a h₁).symm, rfl, (h.high a (not_le.1 h₂)).symm]

theorem BoundedLevels.norm_le_of_total_le_one {x : LatticeFiltration L} {R : ℝ} (h : BoundedLevels x R) (hR : 0 ≤ R) (hm : totalValue L ≤ 1) : coneNorm x ≤ R :=
  (sq_le_sq₀ (coneNorm_nonneg x) hR).1 <| (coneNorm_sq_le_of_steps (h.low _ le_rfl) h.high).trans <|
    mul_le_of_le_one_right (sq_nonneg R) hm

theorem step_discretize_le (x : LatticeFiltration L) {δ : ℝ} (hδ : 0 < δ) (a : ℝ) : (x.discretize δ 0 hδ).step a ≤ x.step a := by
  refine x.anti ?_
  rw [zero_add, sub_zero, ← div_le_iff₀' hδ]
  exact Int.le_ceil _

theorem BoundedLevels.discretize {x : LatticeFiltration L} {R δ : ℝ} (h : BoundedLevels x R) (hδ : 0 < δ) : BoundedLevels (x.discretize δ 0 hδ) (R + δ) where
  low a ha := h.low _ <| by
    have := mul_lt_mul_of_pos_left (Int.ceil_lt_add_one (a / δ)) hδ
    rw [mul_add, mul_div_cancel₀ _ hδ.ne'] at this
    rw [zero_add, sub_zero]
    linarith
  high a ha := le_bot_iff.1 ((step_discretize_le x hδ a).trans (h.high a (by linarith)).le)

theorem BoundedLevels.finite_range_discretize {x : LatticeFiltration L} {R δ : ℝ} (h : BoundedLevels x R) (hδ : 0 < δ) :
    (range (x.discretize δ 0 hδ).step).Finite := by
  have := finite_steps_truncate_discretize x 0 hδ (R + δ).toNNReal
  rwa [((h.discretize hδ).mono (Real.le_coe_toNNReal _)).truncate_eq] at this

theorem BoundedLevels.integral_discretize {x : LatticeFiltration L} {R δ : ℝ} (h : BoundedLevels x R) (hδ : 0 < δ) (χ : L → ℝ) (h₀ : χ ⊥ = 0)
    (h₁ : χ ⊤ = 0) {K : ℕ} (hK : R + δ ≤ K * δ) :
    ∫ a, χ ((x.discretize δ 0 hδ).step a) = δ * ∑ i ∈ Finset.Ioc (-(K : ℤ)) K, χ (x.step (i * δ)) := by
  have exactAtNodes : ∀ i : ℤ, (x.discretize δ 0 hδ).step (δ * i) = x.step (δ * i) := fun i => by
    rw [step_discretize, zero_add, sub_zero, mul_div_cancel_left₀ _ hδ.ne', Int.ceil_intCast]
  have hW := (h.discretize hδ).mono hK
  rw [integral_grid_steps hδ (r := K) (fun a => by rw [exactAtNodes, step_discretize, zero_add, sub_zero])
    (fun a ha => by rw [hW.low a ha, h₁]) fun a ha => by rw [hW.high a ha, h₀]]
  simp only [mul_comm _ δ, exactAtNodes]

-- Project 11 · P.M00188 · lines 111–132
-- At mesh δ the error consists of the total variation term and
-- one allowance ε per interval, all multiplied by δ.
theorem BoundedLevels.step_integral_grid_error {x : LatticeFiltration L} {R φ ε δ : ℝ} (h : BoundedLevels x R) (fin : (range x.step).Finite)
    (hδ : 0 < δ) (hφ : 0 ≤ φ) (χ : L → ℝ) (h₀ : χ ⊥ = 0) (h₁ : χ ⊤ = 0)
    (hValueDifference : ∀ a b, a ≤ b → |χ (x.step a) - χ (x.step b)| ≤ φ * (val (x.step a) - val (x.step b)) + ε)
    {K : ℕ} (hK : R ≤ K * δ) :
    |(∫ a, χ (x.step a)) - δ * ∑ i ∈ Finset.Ioc (-(K : ℤ)) K, χ (x.step (i * δ))| ≤
      δ * (φ * totalValue L + 2 * K * ε) := by
  have int := integrable_comp_step_of_finite fin χ h₀ h₁
  have main := grid_integration_error hδ hφ (fun a b => int.intervalIntegrable)
    (fun a b hab => val_mono (x.anti hab)) hValueDifference (-K) (2 * K)
  have e₁ : -(K : ℤ) + (2 * K : ℕ) = K := by push_cast; ring
  have e₂ : (((-K : ℤ) : ℝ) + (2 * K : ℕ)) * δ = K * δ := by push_cast; ring
  have e₃ : ((-K : ℤ) : ℝ) * δ = -(K * δ) := by push_cast; ring
  have hW := h.mono hK
  rw [e₁, e₂, e₃, intervalIntegral.integral_eq_integral_of_support_subset] at main
  · refine main.trans (mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left ?_ hφ) (by simp)) hδ.le)
    linarith [val_le_total (x.step (-(K * δ))), val_nonneg (x.step (K * δ))]
  · intro a ha
    by_contra hn
    refine ha (?_ : χ (x.step a) = 0)
    rcases not_and_or.1 hn with h' | h'
    · rw [hW.low a (not_lt.1 h'), h₁]
    · rw [hW.high a (not_le.1 h'), h₀]

theorem dist_translate_self (hm : totalValue L = 1) (x : LatticeFiltration L) (c : ℝ) : dist (x.translate c) x = |c| := by
  rw [← Real.sqrt_sq dist_nonneg, ← Real.sqrt_sq_eq_abs, dist_sq_eq, ← coneInner_self, ← coneInner_self, coneInner_translate_left,
    coneInner_translate_right, coneInner_translate_left, firstMoment_translate, hm]
  congr 1
  ring

theorem abs_firstMoment_sub_le (hm : totalValue L = 1) (x y : LatticeFiltration L) : |x.firstMoment - y.firstMoment| ≤ dist x y := by
  have h := abs_coneInner_sub_le (const 1) x y
  have e : coneNorm (const 1 : LatticeFiltration L) = 1 := by
    rw [← Real.sqrt_sq (coneNorm_nonneg _), ← coneInner_self, coneInner_const, firstMoment_const, hm]
    simp
  rwa [coneInner_const, coneInner_const, e, one_mul, one_mul, one_mul] at h

theorem dist_subtractFirstMoment_le (hm : totalValue L = 1) (x y : LatticeFiltration L) : dist x.subtractFirstMoment y.subtractFirstMoment ≤ 2 * dist x y := by
  have h₁ := dist_triangle x.subtractFirstMoment (y.translate (-x.firstMoment)) y.subtractFirstMoment
  have h₂ : dist x.subtractFirstMoment (y.translate (-x.firstMoment)) = dist x y := dist_translate x y _
  have h₃ : dist (y.translate (-x.firstMoment)) y.subtractFirstMoment = |y.firstMoment - x.firstMoment| := by
    rw [← dist_translate_self hm y.subtractFirstMoment, subtractFirstMoment, translate_translate]
    congr 2
    ring
  have h₄ := abs_firstMoment_sub_le hm y x
  rw [dist_comm] at h₄
  linarith

end LatticeFiltration
end LinearSystems
end

-- Project 11 · P.M81629
section
open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
namespace LinearSystems
namespace LatticeFiltration
open MetricCone ValuedLattice
variable {L L' : Type*} [CompleteValuedLattice L] [CompleteValuedLattice L']

theorem rel_map_le {f : L → L'} (hf : Monotone f)
    (hValueDifference : ∀ a b, b ≤ a → val (f a) - val (f b) ≤ val a - val b) (a b : L) : rel (f a) (f b) ≤ rel a b := by
  have h₁ := hValueDifference a (a ⊓ b) inf_le_left
  have h₂ := val_mono (hf.map_inf_le a b)
  rw [rel, rel]
  linarith

-- Project 11 · P.M81629 · lines 25–42
theorem step_le_of_tendsto {f : L → L'} (hf : Monotone f)
    (hValueDifference : ∀ a b, b ≤ a → val (f a) - val (f b) ≤ val a - val b) {α : Type*} {l : Filter α} [l.NeBot]
    {x : α → LatticeFiltration L} {y : α → LatticeFiltration L'} {x₀ : LatticeFiltration L} {y₀ : LatticeFiltration L'} (hx : Tendsto x l (𝓝 x₀)) (hy : Tendsto y l (𝓝 y₀))
    (h : ∀ n a, f ((x n).step a) ≤ (y n).step a) (a : ℝ) : f (x₀.step a) ≤ y₀.step a := by
  rw [y₀.left a]
  refine le_iInf₂ fun b hb => le_of_rel_nonpos ?_
  obtain ⟨r, hr, rfl⟩ : ∃ r > 0, b = a - r - r := ⟨(a - b) / 2, by linarith [mem_Iio.1 hb], by ring⟩
  have bound : ∀ n, r ^ 2 * rel (f (x₀.step a)) (y₀.step (a - r - r)) ≤ dist x₀ (x n) ^ 2 + dist (y n) y₀ ^ 2 := by
    intro n
    have h₁ := rel_triangle (f (x₀.step a)) (f ((x n).step (a - r))) (y₀.step (a - r - r))
    have h₂ := rel_map_le hf hValueDifference (x₀.step a) ((x n).step (a - r))
    have h₃ := rel_mono_left (h n (a - r)) (y₀.step (a - r - r))
    have h₄ := mul_le_mul_of_nonneg_left (h₁.trans (add_le_add h₂ h₃)) (sq_nonneg r)
    linarith [sq_shift_mul_rel_le_dist_sq x₀ (x n) a hr, sq_shift_mul_rel_le_dist_sq (y n) y₀ (a - r) hr]
  have lim : Tendsto (fun n => dist x₀ (x n) ^ 2 + dist (y n) y₀ ^ 2) l (𝓝 0) := by
    simpa using (((tendsto_const_nhds (x := x₀)).dist hx).pow 2).add ((hy.dist (tendsto_const_nhds (x := y₀))).pow 2)
  have := ge_of_tendsto' lim bound
  exact nonpos_of_mul_nonpos_right this (by positivity)

-- Project 11 · P.M81629 · lines 44–50
-- Ordered steps imply that the joint law lives on u ≤ v. The mean
-- absolute difference is then exactly the gap of first moments.
theorem dist_sq_le_moment_gap {x y : LatticeFiltration L} {R : ℝ} (hx : BoundedLevels x R) (hy : BoundedLevels y R)
    (h : ∀ a, x.step a ≤ y.step a) : dist x y ^ 2 ≤ 2 * R * (y.firstMoment - x.firstMoment) := by
  have e : ∫ p, |p.1 - p.2| ∂jointMeasure x y = y.firstMoment - x.firstMoment := by
    rw [firstMoment_eq_integral_fst x y, firstMoment_eq_integral_snd x y, ← integral_sub (integrable_snd x y) (integrable_fst x y)]
    refine integral_congr_ae ((ae_fst_le_snd_of_steps h).mono fun p hp => ?_)
    simp only [abs_sub_comm p.1, abs_of_nonneg (sub_nonneg.2 hp)]
  exact e ▸ (sq_bounds_of_boundedLevels hx hy).1

theorem dist_truncate_le_of_bounded {x y : LatticeFiltration L} {R : ℝ≥0} (hy : BoundedLevels y R) : dist x (x.truncate R) ≤ 2 * dist x y := by
  have h₁ := (lipschitz_truncate (L := L) R).dist_le_mul y x
  rw [hy.truncate_eq, NNReal.coe_one, one_mul, dist_comm y x] at h₁
  linarith [dist_triangle x y (x.truncate R)]

theorem dist_truncate_le_of_le (x : LatticeFiltration L) {A B : ℝ≥0} (h : A ≤ B) : dist x (x.truncate B) ≤ 2 * dist x (x.truncate A) :=
  dist_truncate_le_of_bounded ((boundedLevels_truncate x A).mono h)

theorem boundedLevels_iff {x : LatticeFiltration L} {R : ℝ} : BoundedLevels x R ↔
    (∀ a, (const (-R) : LatticeFiltration L).step a ≤ x.step a) ∧ ∀ a, x.step a ≤ (const R : LatticeFiltration L).step a := by
  constructor
  · refine fun h => ⟨fun a => ?_, fun a => ?_⟩ <;> rw [step_const] <;> split_ifs with ha
    exacts [(h.low a ha).ge, bot_le, le_top, (h.high a (not_le.1 ha)).le]
  · exact fun h => ⟨fun a ha => top_unique ((step_const_of_le ha).ge.trans (h.1 a)),
      fun a ha => bot_unique ((h.2 a).trans (step_const_of_lt ha).le)⟩

theorem BoundedLevels.norm_le {x : LatticeFiltration L} {R : ℝ} (h : BoundedLevels x R) (hR : 0 ≤ R) : coneNorm x ≤ R * √(totalValue L) := by
  refine (pow_le_pow_iff_left₀ (coneNorm_nonneg x) (by positivity) two_ne_zero).1 ?_
  rw [mul_pow, Real.sq_sqrt CompleteValuedLattice.total_nonneg]
  exact coneNorm_sq_le_of_steps (h.low _ le_rfl) h.high

-- Project 11 · P.M81629 · lines 73–104
-- The gap is nonnegative and has integral zero. Its continuity from
-- the left upgrades almost-everywhere vanishing to every level.
theorem indicator_bound_of_pairing {J : Type*} (s : Finset J) {V y : LatticeFiltration L} {z : J → LatticeFiltration L}
    (pos : ∀ a, ∑ j ∈ s, coneInner (indicatorFiltration (V.step a)) (z j) ≤ coneInner (indicatorFiltration (V.step a)) y) (hm : y.firstMoment = ∑ j ∈ s, (z j).firstMoment)
    (h : coneInner V y ≤ ∑ j ∈ s, coneInner V (z j)) (a : ℝ) : coneInner (indicatorFiltration (V.step a)) y ≤ ∑ j ∈ s, coneInner (indicatorFiltration (V.step a)) (z j) := by
  obtain ⟨centeredPairing, hCentered⟩ : ∃ centeredPairing : LatticeFiltration L → ℝ → ℝ,
      ∀ w b, centeredPairing w b = coneInner (indicatorFiltration (V.step b)) w - if b ≤ 0 then w.firstMoment else 0 := ⟨_, fun _ _ => rfl⟩
  obtain ⟨ε, hε⟩ : ∃ ε : ℝ → ℝ, ∀ b, ε b = coneInner (indicatorFiltration (V.step b)) y - ∑ j ∈ s, coneInner (indicatorFiltration (V.step b)) (z j) :=
    ⟨_, fun _ => rfl⟩
  have int : ∀ w, Integrable (centeredPairing w) := fun w => funext (hCentered w) ▸ integrable_centered_inner_step V w
  have eq : ∀ w, ∫ b, centeredPairing w b = coneInner V w := fun w => by simp only [hCentered, ← coneInner_eq_integral_steps]
  have split : ε = fun b => centeredPairing y b - ∑ j ∈ s, centeredPairing (z j) b := funext fun b => by
    simp only [hε, hCentered, hm, Finset.sum_sub_distrib]
    split_ifs <;> simp
  have integrableSum : Integrable fun b => ∑ j ∈ s, centeredPairing (z j) b := integrable_finsetSum s fun j _ => int _
  have integrableGap : Integrable ε := split ▸ (int y).sub integrableSum
  have nonneg : 0 ≤ ε := fun b => hε b ▸ sub_nonneg.2 (pos b)
  have zero : ∫ b, ε b = 0 := by
    refine le_antisymm ?_ (integral_nonneg nonneg)
    rw [split, integral_sub (int _) integrableSum, integral_finsetSum s fun j _ => int _]
    simpa only [eq, sub_nonpos] using h
  have ae := (integral_eq_zero_iff_of_nonneg nonneg integrableGap).1 zero
  have cont : ∀ w : LatticeFiltration L, Tendsto (fun b => coneInner (indicatorFiltration (V.step b)) w) (𝓝[<] a) (𝓝 (coneInner (indicatorFiltration (V.step a)) w)) :=
    fun w => ((continuous_coneInner.comp (Continuous.prodMk_left w)).tendsto _).comp (tendsto_indicator_step_left V a)
  have gapContinuousLeft : Tendsto ε (𝓝[<] a) (𝓝 (ε a)) := by
    rw [funext hε]
    exact (cont y).sub (tendsto_finsetSum s fun j _ => cont _)
  have : ε a = 0 := by
    refine tendsto_nhds_unique_of_frequently_eq gapContinuousLeft tendsto_const_nhds
      ((nhdsLT_basis a).frequently_iff.2 fun l hl => ?_)
    by_contra! hNoZero
    have := measure_mono_null (s := Ioo l a) (fun b hb => hNoZero b hb) ae
    simp [hl.not_ge] at this
  exact (sub_eq_zero.1 (hε a ▸ this)).le

end LatticeFiltration
end LinearSystems
end

end RationalAbcReading.LocalGeometry
end
