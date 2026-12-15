import RationalAbc.LocalEstimate.FiltrationApproximation
import RationalAbc.Lifts.GeodesicInequalities

/-!
# What a small quotient loses in the filtration metric

Replace each step S by S ⊔ O in the quotient interval [O, ⊤].
A directed relative value decreases by at most val O. On bounded
levels the error integrates over a rectangle with both sides 2R.
The two directed integrals and the factor 2 in squared distance
give an error bound of 16 R² val O. Truncating both filtrations
first gives a distance estimate without a bound on their levels.

A second estimate works on any Hadamard cones. For a homogeneous
contraction, the squared error in preserving a doubled midpoint is
bounded by the loss of squared distance between its endpoints.

Reading edition of Alpöge–Anonymous–Claude, project 11.
-/

noncomputable section
namespace RationalAbcReading.LocalGeometry
open RationalAbcReading.Lifts

-- Project 11 · P.M83693
section
open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
namespace LinearSystems.QuotientMetric
open MetricCone ValuedLattice LatticeFiltration
variable {L L' : Type*} [CompleteValuedLattice L] [CompleteValuedLattice L']

-- Project 11 · P.M83693 · lines 15–39
-- For r > 2R every contribution from the original pair is zero.
private theorem shiftedRelativeIntegral_le_add {x y : LatticeFiltration L} {x' y' : LatticeFiltration L'} {R δ : ℝ} (hx : x.BoundedLevels R) (hy : y.BoundedLevels R)
    (h : ∀ a b, rel (x.step a) (y.step b) ≤ rel (x'.step a) (y'.step b) + δ) {r : ℝ} (hr : 0 < r) :
    shiftedRelativeIntegral x y r ≤ shiftedRelativeIntegral x' y' r + (Ioc 0 (2 * R)).indicator (fun _ => 2 * R * δ) r := by
  have high : ∀ a, R < a → rel (x.step a) (y.step (a - r)) = 0 := fun a ha => relative_zero ((hx.high a ha).trans_le bot_le)
  have low : ∀ a, a - r ≤ -R → rel (x.step a) (y.step (a - r)) = 0 := fun a ha =>
    relative_zero (le_top.trans_eq (hy.low _ ha).symm)
  rcases le_or_gt r (2 * R) with h₂ | h₂
  · have integrable : Integrable ((Ioc (-R) R).indicator fun _ : ℝ => δ) :=
      (integrableOn_const measure_Ioc_lt_top.ne).integrable_indicator measurableSet_Ioc
    have area : ∫ a, (Ioc (-R) R).indicator (fun _ : ℝ => δ) a = 2 * R * δ := by
      rw [integral_indicator_const _ measurableSet_Ioc, Real.volume_real_Ioc_of_le (by linarith), smul_eq_mul]
      ring
    rw [indicator_of_mem (show r ∈ Ioc 0 (2 * R) from ⟨hr, h₂⟩), ← area, shiftedRelativeIntegral, shiftedRelativeIntegral,
      ← integral_add (integrable_rel x' y' r hr.le) integrable]
    refine integral_mono (integrable_rel x y r hr.le) ((integrable_rel x' y' r hr.le).add integrable) fun a => ?_
    by_cases ha : a ∈ Ioc (-R) R
    · simpa only [indicator_of_mem ha] using h a (a - r)
    · have zero : rel (x.step a) (y.step (a - r)) = 0 := by
        rcases not_and_or.1 ha with h' | h'
        exacts [low a (by linarith [not_lt.1 h']), high a (not_le.1 h')]
      simpa only [indicator_of_notMem ha, add_zero, zero] using rel_nonneg _ _
  · rw [indicator_of_notMem (fun h' => h₂.not_ge h'.2), add_zero]
    refine integral_mono (integrable_rel x y r hr.le) (integrable_rel x' y' r hr.le) fun a => ?_
    have zero : rel (x.step a) (y.step (a - r)) = 0 := (lt_or_ge R a).elim (high a) fun h' => low a (by linarith)
    simpa only [zero] using rel_nonneg _ _

-- Project 11 · P.M83693 · lines 41–52
private theorem integral_le_add {x y : LatticeFiltration L} {x' y' : LatticeFiltration L'} {R δ : ℝ} (hR : 0 ≤ R) (hx : x.BoundedLevels R)
    (hy : y.BoundedLevels R) (h : ∀ a b, rel (x.step a) (y.step b) ≤ rel (x'.step a) (y'.step b) + δ) :
    ∫ r in Ioi 0, shiftedRelativeIntegral x y r ≤ (∫ r in Ioi 0, shiftedRelativeIntegral x' y' r) + 4 * R ^ 2 * δ := by
  have integrable : IntegrableOn ((Ioc 0 (2 * R)).indicator fun _ : ℝ => 2 * R * δ) (Ioi 0) :=
    ((integrableOn_const measure_Ioc_lt_top.ne).integrable_indicator measurableSet_Ioc).integrableOn
  have area : ∫ r in Ioi 0, (Ioc 0 (2 * R)).indicator (fun _ : ℝ => 2 * R * δ) r = 4 * R ^ 2 * δ := by
    rw [setIntegral_indicator measurableSet_Ioc, inter_eq_right.2 Ioc_subset_Ioi_self, setIntegral_const,
      Real.volume_real_Ioc_of_le (by linarith), smul_eq_mul]
    ring
  rw [← area, ← integral_add (integrableOn_shiftedRelativeIntegral x' y') integrable]
  exact setIntegral_mono_on (integrableOn_shiftedRelativeIntegral x y) ((integrableOn_shiftedRelativeIntegral x' y').add integrable) measurableSet_Ioi
    fun r hr => shiftedRelativeIntegral_le_add hx hy h hr

-- Project 11 · P.M83693 · lines 54–59
private theorem dist_sq_eq_both_integrals (x y : LatticeFiltration L) :
    dist x y ^ 2 = 2 * ((∫ r in Ioi 0, shiftedRelativeIntegral x y r) + ∫ r in Ioi 0, shiftedRelativeIntegral y x r) := by
  have nonneg : ∀ x y : LatticeFiltration L, 0 ≤ ∫ r in Ioi 0, shiftedRelativeIntegral x y r := fun x y =>
    integral_nonneg fun r => integral_nonneg fun a => rel_nonneg _ _
  rw [dist_eq_sqrt_integral, integral_add (integrableOn_shiftedRelativeIntegral x y) (integrableOn_shiftedRelativeIntegral y x),
    Real.sq_sqrt (by linarith [nonneg x y, nonneg y x])]

-- Project 11 · P.M83693 · lines 61–66
theorem dist_sq_le_of_relative_bounds {x y : LatticeFiltration L} {x' y' : LatticeFiltration L'} {R δ : ℝ} (hR : 0 ≤ R) (hx : x.BoundedLevels R)
    (hy : y.BoundedLevels R) (h : ∀ a b, rel (x.step a) (y.step b) ≤ rel (x'.step a) (y'.step b) + δ)
    (h' : ∀ a b, rel (y.step a) (x.step b) ≤ rel (y'.step a) (x'.step b) + δ) :
    dist x y ^ 2 ≤ dist x' y' ^ 2 + 16 * R ^ 2 * δ := by
  rw [dist_sq_eq_both_integrals, dist_sq_eq_both_integrals]
  linarith [integral_le_add hR hx hy h, integral_le_add hR hy hx h']

-- Project 11 · P.M83693 · lines 68–79
-- Subtracting val O cancels when we take the relative value.
theorem relative_le_quotient_add (O S T : L) : rel S T ≤ rel (intervalProjection O ⊤ S) (intervalProjection O ⊤ T) + val O := by
  have e : rel (intervalProjection O ⊤ S) (intervalProjection O ⊤ T) = rel (S ⊔ O) (T ⊔ O) := by
    change val (S ⊓ ⊤ ⊔ O) - val O - (val ((S ⊓ ⊤ ⊔ O) ⊓ (T ⊓ ⊤ ⊔ O)) - val O) = _
    rw [inf_top_eq, inf_top_eq, rel]
    ring
  have h₁ := rel_triangle S (T ⊔ O) T
  have h₂ := rel_mono_left (le_sup_left : S ≤ S ⊔ O) (T ⊔ O)
  have h₃ := rel_sup_left_le T O T
  have h₄ := CompleteValuedLattice.val_nonneg (O ⊓ T)
  rw [relative_zero le_rfl, zero_add] at h₃
  rw [e]
  linarith [show rel O T = val O - val (O ⊓ T) from rfl]

-- Project 11 · P.M83693 · lines 81–103
-- Spend ε/5 on the bounded comparison and on each of the four tails.
theorem dist_le_quotient_add (x y : LatticeFiltration L) {ε : ℝ} (hε : 0 < ε) : ∃ δ > 0, ∀ O : L, val O ≤ δ →
    dist x y ≤ dist (restrictInterval O ⊤ x) (restrictInterval O ⊤ y) + ε := by
  have close : ∀ z : LatticeFiltration L, ∀ᶠ R : ℝ≥0 in atTop, dist (truncate R z) z < ε / 5 := fun z =>
    Metric.tendsto_nhds.1 (tendsto_truncate z) _ (by positivity)
  obtain ⟨R, hx, hy⟩ := ((close x).and (close y)).exists
  refine ⟨(ε / 5) ^ 2 / (16 * R ^ 2 + 1), by positivity, fun O hO => ?_⟩
  have small : 16 * (R : ℝ) ^ 2 * val O ≤ (ε / 5) ^ 2 := by
    rw [le_div_iff₀ (by positivity)] at hO
    nlinarith [CompleteValuedLattice.val_nonneg O]
  have sq := dist_sq_le_of_relative_bounds (x' := restrictInterval O ⊤ (truncate R x)) (y' := restrictInterval O ⊤ (truncate R y)) R.coe_nonneg
    (boundedLevels_truncate x R) (boundedLevels_truncate y R) (fun _ _ => relative_le_quotient_add O _ _) fun _ _ => relative_le_quotient_add O _ _
  have bounded : dist (truncate R x) (truncate R y) ≤ dist (restrictInterval O ⊤ (truncate R x)) (restrictInterval O ⊤ (truncate R y)) + ε / 5 := by
    refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
    have := mul_nonneg (dist_nonneg (x := restrictInterval O ⊤ (truncate R x)) (y := restrictInterval O ⊤ (truncate R y))) hε.le
    linarith [add_sq (dist (restrictInterval O ⊤ (truncate R x)) (restrictInterval O ⊤ (truncate R y))) (ε / 5)]
  have contract : ∀ z z' : LatticeFiltration L, dist (restrictInterval O ⊤ z) (restrictInterval O ⊤ z') ≤ dist z z' := fun z z' => by
    simpa using (lipschitz_restrictInterval O ⊤).dist_le_mul z z'
  have h₁ := dist_triangle4 x (truncate R x) (truncate R y) y
  have h₂ := dist_triangle4 (restrictInterval O ⊤ (truncate R x)) (restrictInterval O ⊤ x) (restrictInterval O ⊤ y) (restrictInterval O ⊤ (truncate R y))
  have h₃ := contract y (truncate R y)
  rw [dist_comm x (truncate R x)] at h₁
  rw [dist_comm y (truncate R y)] at h₃
  linarith [contract (truncate R x) x]

-- Project 11 · P.M83693 · lines 105–115
-- The CAT(0) midpoint inequality estimates the image of the old
-- midpoint against the midpoint of the two images.
theorem box_defect_sq_le {X Y : Type*} [MetricSpace X] [MetricCone X] [HadamardSpace X] [MetricSpace Y] [MetricCone Y]
    [HadamardSpace Y] {f : X → Y} (hf : ∀ x y, dist (f x) (f y) ≤ dist x y) (hs : ∀ (a : ℝ≥0) x, f (a • x) = a • f x)
    (x y : X) : dist (f (x ⊞₂ y)) (f x ⊞₂ f y) ^ 2 ≤ dist x y ^ 2 - dist (f x) (f y) ^ 2 := by
  have half : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := by norm_num
  have h₁ := (hf _ _).trans_eq ((dist_comm _ _).trans (HadamardSpace.dist_geodesic_left x y half))
  have h₂ := (hf _ _).trans_eq (HadamardSpace.dist_geodesic_right x y half)
  have midpoint := HadamardSpace.cn_mid (f x) (f y) (f (HadamardSpace.geodesic x y (1 / 2)))
  have s₁ := pow_le_pow_left₀ dist_nonneg h₁ 2
  have s₂ := pow_le_pow_left₀ dist_nonneg h₂ 2
  rw [box, box, hs, MetricCone.dist_smul, HadamardSpace.mid, NNReal.coe_ofNat]
  nlinarith

end LinearSystems.QuotientMetric
end

end RationalAbcReading.LocalGeometry
end
