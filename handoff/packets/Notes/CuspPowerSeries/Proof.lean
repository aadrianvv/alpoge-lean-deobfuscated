module
public import Mathlib.Analysis.Analytic.OfScalars
public import Mathlib.Analysis.Analytic.Uniqueness
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Analysis.Complex.Periodic
public import Mathlib.Analysis.Complex.TaylorSeries
public import Mathlib.Analysis.Complex.UpperHalfPlane.Exp
public import Mathlib.Analysis.Complex.UpperHalfPlane.Manifold

@[expose] public section

namespace CuspPowerSeriesTeaching

open UpperHalfPlane Function.Periodic Filter Topology
open scoped Manifold Nat

/-- Test the radius at a nonnegative real point of each smaller modulus.
Project 04, P.M60229:17–38. -/
theorem powerSeriesOnDisk {a : ℕ → ℂ} {r : ℝ} (radiusPositive : 0 < r)
    (converges : ∀ z ∈ Metric.ball (0 : ℂ) r, Summable fun n => a n * z ^ n) :
    HasFPowerSeriesOnBall (fun z => ∑' n, a n * z ^ n)
      (FormalMultilinearSeries.ofScalars ℂ a) 0 (ENNReal.ofReal r) := by
  let series := FormalMultilinearSeries.ofScalars ℂ a
  have radiusBound : ENNReal.ofReal r ≤ series.radius := by
    refine ENNReal.le_of_forall_nnreal_lt fun s inside => ?_
    have sInside : (s : ℝ) < r := by
      simpa using (ENNReal.lt_ofReal_iff_toReal_lt (by simp)).mp inside
    let sample : ℂ := (s : ℝ)
    have sampleNorm : ‖sample‖ = (s : ℝ) := by
      simp [sample, abs_of_nonneg s.coe_nonneg]
    have sampleInside : sample ∈ Metric.ball (0 : ℂ) r := by
      simpa [Metric.mem_ball, dist_eq_norm, sampleNorm] using sInside
    apply series.le_radius_of_summable_norm
    refine (summable_norm_iff.mpr (converges sample sampleInside)).congr fun n => ?_
    rw [norm_mul, norm_pow, sampleNorm]
    simp [series]
  have positive : 0 < ENNReal.ofReal r := ENNReal.ofReal_pos.mpr radiusPositive
  have seriesSum := (series.hasFPowerSeriesOnBall (positive.trans_le radiusBound)).mono
    positive radiusBound
  have sumFormula : series.sum = fun z => ∑' n, a n * z ^ n := by
    funext z
    simp [series, FormalMultilinearSeries.sum, smul_eq_mul, mul_comm]
  rwa [sumFormula] at seriesSum

/-- The nth derivative at zero is n! times the nth scalar coefficient.
Project 04, P.M60229:40–45. -/
theorem derivativeOfPowerSumAtZero {a : ℕ → ℂ} {r : ℝ} (radiusPositive : 0 < r)
    (converges : ∀ z ∈ Metric.ball (0 : ℂ) r, Summable fun n => a n * z ^ n) (n : ℕ) :
    iteratedDeriv n (fun z => ∑' k, a k * z ^ k) 0 = n ! * a n := by
  have series := powerSeriesOnDisk radiusPositive converges
  rw [iteratedDeriv_eq_iteratedFDeriv, ← series.factorial_smul 1 n]
  simp [nsmul_eq_mul]

/-- Analyticity at zero follows from the positive radius.
Project 04, P.M60229:47–50. -/
theorem powerSumAnalyticAtZero {a : ℕ → ℂ} {r : ℝ} (radiusPositive : 0 < r)
    (converges : ∀ z ∈ Metric.ball (0 : ℂ) r, Summable fun n => a n * z ^ n) :
    AnalyticAt ℂ (fun z => ∑' n, a n * z ^ n) 0 :=
  (powerSeriesOnDisk radiusPositive converges).analyticAt

/-- At zero only the constant term can contribute. Project 04, P.M60229:52–53. -/
theorem powerSumSummableAtZero (a : ℕ → ℂ) :
    Summable fun n => a n * (0 : ℂ) ^ n :=
  (hasSum_single 0 fun n nonzero => by simp [zero_pow nonzero]).summable

private theorem summableOnWholeDisk {a : ℕ → ℂ} {F : ℂ → ℂ} {r : ℝ}
    (expansion : ∀ z ∈ Metric.ball (0 : ℂ) r, z ≠ 0 → HasSum (fun n => a n * z ^ n) (F z)) :
    ∀ z ∈ Metric.ball (0 : ℂ) r, Summable fun n => a n * z ^ n := by
  intro z inside
  by_cases atZero : z = 0
  · simpa only [atZero] using powerSumSummableAtZero a
  · exact (expansion z inside atZero).summable

private theorem agreesNearPuncture {F H : ℂ → ℂ} {r : ℝ} (radiusPositive : 0 < r)
    (agrees : ∀ z ∈ Metric.ball (0 : ℂ) r, z ≠ 0 → F z = H z) :
    F =ᶠ[𝓝[≠] 0] H := by
  filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℂ) radiusPositive),
    self_mem_nhdsWithin] with z inside notZero
  exact agrees z inside notZero

/-- If two scalar power series agree on a punctured disk, their analytic germs
at zero agree, and the formal multilinear series of that germ is unique.
Project 04, P.M60229:55–88. -/
theorem coefficientsAgreeOnPuncturedDisk {b c : ℕ → ℂ} {f : ℂ → ℂ} {r : ℝ}
    (radiusPositive : 0 < r)
    (expansionB : ∀ z ∈ Metric.ball (0 : ℂ) r, z ≠ 0 → HasSum (fun n => b n * z ^ n) (f z))
    (expansionC : ∀ z ∈ Metric.ball (0 : ℂ) r, z ≠ 0 → HasSum (fun n => c n * z ^ n) (f z)) :
    b = c := by
  let sumB : ℂ → ℂ := fun z => ∑' n, b n * z ^ n
  let sumC : ℂ → ℂ := fun z => ∑' n, c n * z ^ n
  have seriesB := powerSeriesOnDisk radiusPositive (summableOnWholeDisk expansionB)
  have seriesC := powerSeriesOnDisk radiusPositive (summableOnWholeDisk expansionC)
  have punctured : sumB =ᶠ[𝓝[≠] 0] sumC := agreesNearPuncture radiusPositive fun z inside notZero =>
    (expansionB z inside notZero).tsum_eq.trans (expansionC z inside notZero).tsum_eq.symm
  have limitB : Tendsto sumB (𝓝[≠] 0) (𝓝 (sumB 0)) :=
    seriesB.analyticAt.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have limitC : Tendsto sumC (𝓝[≠] 0) (𝓝 (sumC 0)) :=
    seriesC.analyticAt.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have atZero : sumB 0 = sumC 0 :=
    tendsto_nhds_unique limitB (limitC.congr' punctured.symm)
  exact FormalMultilinearSeries.ofScalars_series_injective ℂ ℂ
    (seriesB.hasFPowerSeriesAt.eq_formalMultilinearSeries_of_eventually
      seriesC.hasFPowerSeriesAt (eventuallyEq_nhds_of_eventuallyEq_nhdsNE punctured atZero))

/-- The explicit radius/height relation, applied to the inverse q-parameter. -/
private theorem liftAboveHeight {h : ℝ} (widthPositive : 0 < h) (Y : ℝ)
    {q : ℂ} (inside : q ∈ Metric.ball (0 : ℂ) (Real.exp (-2 * Real.pi * max Y 0 / h)))
    (notZero : q ≠ 0) :
    ∃ τ : ℍ, Y < τ.im ∧ (τ : ℂ) = invQParam h q ∧ qParam h τ = q := by
  have mapsToQ : qParam h (invQParam h q) = q := qParam_right_inv widthPositive.ne' notZero
  have normSmall : ‖q‖ < Real.exp (-2 * Real.pi * max Y 0 / h) := by
    simpa using inside
  have above : max Y 0 < (invQParam h q).im := by
    apply (norm_qParam_lt_iff widthPositive (max Y 0) _).mp
    rwa [mapsToQ]
  exact ⟨⟨invQParam h q, (le_max_right Y 0).trans_lt above⟩,
    (le_max_left Y 0).trans_lt above, rfl, mapsToQ⟩

/-- A periodic holomorphic function with the given series above some height
has that same series at every point of the upper half-plane.
Project 04, P.M60229:90–161. -/
theorem cuspExpansionAtEveryHeight {h : ℝ} (widthPositive : 0 < h) {G : ℍ → ℂ}
    (holomorphic : MDiff G) (periodic : ∀ τ : ℍ, G (h +ᵥ τ) = G τ)
    {a : ℕ → ℂ} {Y : ℝ} (highExpansion : ∀ τ : ℍ, Y < τ.im →
      HasSum (fun n => a n * qParam h τ ^ n) (G τ)) (τ : ℍ) :
    HasSum (fun n => a n * qParam h τ ^ n) (G τ) := by
  let complexLift : ℂ → ℂ := G ∘ ofComplex
  have periodLift : Function.Periodic complexLift h := periodic_comp_ofComplex periodic
  let cusp := cuspFunction h complexLift
  let radius := Real.exp (-2 * Real.pi * max Y 0 / h)
  let powerSum : ℂ → ℂ := fun z => ∑' n, a n * z ^ n
  have radiusPositive : 0 < radius := Real.exp_pos _
  -- Every nonzero q in this disk is an actual point of the high-cusp expansion.
  have localExpansion : ∀ q ∈ Metric.ball (0 : ℂ) radius, q ≠ 0 →
      HasSum (fun n => a n * q ^ n) (cusp q) := by
    intro q inside notZero
    obtain ⟨τ', high, inversePoint, parameter⟩ := liftAboveHeight widthPositive Y inside notZero
    have cuspAtQ : cusp q = G τ' := by
      simp only [cusp, cuspFunction_eq_of_nonzero _ _ notZero, complexLift, Function.comp_apply,
        ← inversePoint, ofComplex_apply]
    simpa only [parameter, cuspAtQ] using highExpansion τ' high
  have converges := summableOnWholeDisk localExpansion
  have analyticSum : AnalyticAt ℂ powerSum 0 := powerSumAnalyticAtZero radiusPositive converges
  have punctured : cusp =ᶠ[𝓝[≠] 0] powerSum :=
    agreesNearPuncture radiusPositive fun q inside notZero =>
      (localExpansion q inside notZero).tsum_eq.symm
  have atZero : cusp 0 = powerSum 0 := by
    have limit : Tendsto cusp (𝓝[≠] 0) (𝓝 (powerSum 0)) :=
      (analyticSum.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr' punctured.symm
    change cuspFunction h complexLift 0 = powerSum 0
    rw [cuspFunction_zero_eq_limUnder_nhds_ne]
    exact limit.limUnder_eq
  have fullGerm := eventuallyEq_nhds_of_eventuallyEq_nhdsNE punctured atZero
  -- The germ fills the puncture; elsewhere on the unit disk use periodicity.
  have holomorphicOnDisk : DifferentiableOn ℂ cusp (Metric.ball 0 1) := by
    intro q inside
    by_cases zero : q = 0
    · simpa only [zero] using
        (analyticSum.differentiableAt.congr_of_eventuallyEq fullGerm).differentiableWithinAt
    · have normSmall : ‖q‖ < 1 := by simpa using inside
      have above := im_invQParam_pos_of_norm_lt_one widthPositive normSmall zero
      have onUpper := (mdifferentiable_iff.mp holomorphic _ above).differentiableAt
        ((isOpen_lt continuous_const Complex.continuous_im).mem_nhds above)
      have atParameter := differentiableAt_cuspFunction widthPositive.ne' periodLift onUpper
      rw [qParam_right_inv widthPositive.ne' zero] at atParameter
      exact atParameter.differentiableWithinAt
  have parameterInside : qParam h τ ∈ Metric.ball (0 : ℂ) 1 := by
    simpa using norm_qParam_lt_one widthPositive τ.im_pos
  have taylor := Complex.hasSum_taylorSeries_on_ball holomorphicOnDisk parameterInside
  have cuspAtParameter : cusp (qParam h τ) = G τ := by
    simp only [cusp, eq_cuspFunction widthPositive.ne' periodLift, complexLift,
      Function.comp_apply, ofComplex_apply]
  rw [cuspAtParameter] at taylor
  have normalizedDerivative (n : ℕ) :
      (n ! : ℂ)⁻¹ * iteratedDeriv n cusp 0 = a n := by
    rw [fullGerm.iteratedDeriv_eq, derivativeOfPowerSumAtZero radiusPositive converges]
    have factorialNonzero : (n ! : ℂ) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
    exact inv_mul_cancel_left₀ factorialNonzero _
  refine taylor.congr_fun fun n => ?_
  simp only [sub_zero, smul_eq_mul]
  rw [mul_comm (qParam h τ ^ n), ← mul_assoc, normalizedDerivative]

end CuspPowerSeriesTeaching
