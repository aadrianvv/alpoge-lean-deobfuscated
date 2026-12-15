import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
The large-radius comparison in the three-pole height integral is one
fixed complex kernel. Its pole at zero is cut off. Near its remaining
pole at -1, use local inverse-distance integrability. Away from that
pole, the triangle inequality gives an integrable cubic tail.
-/

open MeasureTheory
open scoped ENNReal NNReal

namespace ComplexOuterKernelIntegrability

-- Project 03, P.M61702:11–25 (w997550).
/-- Translate the local power-integrability criterion on the complex plane. -/
theorem integrableBallPower (center : ℂ) {power : ℝ} (radius : ℝ) (subcritical : power < 2) :
    Integrable ((Metric.ball center radius).indicator fun z : ℂ => ‖z - center‖ ^ (-power)) := by
  have centered : IntegrableOn (fun z : ℂ => ‖z‖ ^ (-power)) (Metric.ball 0 radius) := by
    refine integrableOn_ball_of_norm_le_rpow (C := 1) (α := power) (by simp)
      (by simpa using subcritical) (Filter.Eventually.of_forall fun z => ?_)
      (measurable_norm.pow_const _).aestronglyMeasurable
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _), one_mul]
  have translationPreservesVolume := measurePreserving_sub_right (volume : Measure ℂ) center
  have translationEmbedding :
      MeasurableEmbedding (fun z : ℂ => z - center) :=
    (MeasurableEquiv.subRight center).measurableEmbedding
  have translated := (translationPreservesVolume.integrableOn_comp_preimage translationEmbedding).2 centered
  have translatedBall : (fun z : ℂ => z - center) ⁻¹' Metric.ball 0 radius = Metric.ball center radius := by
    ext z
    simp [Metric.mem_ball, dist_eq_norm]
  rw [translatedBall] at translated
  exact translated.integrable_indicator measurableSet_ball

/-- Two distances, both at least one half, give cubic radial decay. -/
private theorem inverseProductLeCubicTail {a b : ℝ} (aAway : 1 / 2 ≤ a) (bAway : 1 / 2 ≤ b)
    (triangle : a ≤ b + 1) : (a ^ 2)⁻¹ * b⁻¹ ≤ 45 * ((1 + a) ^ 3)⁻¹ := by
  have aPositive : 0 < a := by linarith
  have bPositive : 0 < b := by linarith
  have radialLeA : 1 + a ≤ 3 * a := by linarith
  have radialLeB : 1 + a ≤ 5 * b := by linarith
  have productLower :
      (1 + a) ^ 3 ≤ 45 * (a ^ 2 * b) := calc
    (1 + a) ^ 3 = (1 + a) ^ 2 * (1 + a) := by ring
    _ ≤ (3 * a) ^ 2 * (5 * b) :=
      mul_le_mul (pow_le_pow_left₀ (by positivity) radialLeA 2) radialLeB (by positivity) (by positivity)
    _ = _ := by ring
  calc
    (a ^ 2)⁻¹ * b⁻¹ = 1 / (a ^ 2 * b) := by rw [one_div, mul_inv]
    _ ≤ 45 / (1 + a) ^ 3 := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      simpa only [one_mul] using productLower
    _ = 45 * ((1 + a) ^ 3)⁻¹ := div_eq_mul_inv _ _

-- Project 03, P.M61702:118–167 (w842813).
/-- The outer model kernel is locally integrable at -1 and decays cubically at infinity. -/
theorem integrableShiftedInverseTail :
    Integrable ({w : ℂ | 1 / 2 < ‖w‖}.indicator fun w : ℂ => (‖w‖ ^ 2)⁻¹ * ‖w + 1‖⁻¹) := by
  let nearPole : ℂ → ℝ :=
    (Metric.ball (-1) (1 / 2)).indicator fun w : ℂ => ‖w - (-1)‖ ^ (-(1 : ℝ))
  let radialTail : ℂ → ℝ := fun w => (1 + ‖w‖) ^ (-(3 : ℝ))
  have poleIntegrable : Integrable nearPole :=
    integrableBallPower (-1) (1 / 2) (power := 1) (by norm_num)
  have tailIntegrable : Integrable radialTail :=
    integrable_one_add_norm (E := ℂ) (μ := volume) (r := 3)
      (by rw [Complex.finrank_real_complex]; norm_num)
  have regionMeasurable : MeasurableSet {w : ℂ | 1 / 2 < ‖w‖} :=
    measurableSet_lt measurable_const measurable_norm
  refine ((poleIntegrable.const_mul 4).add (tailIntegrable.const_mul 45)).mono'
    ((((measurable_norm.pow_const 2).inv).mul
      (measurable_norm.comp (by fun_prop)).inv).indicator regionMeasurable).aestronglyMeasurable
    (Filter.Eventually.of_forall fun w => ?_)
  change ‖({z : ℂ | 1 / 2 < ‖z‖}.indicator fun z => (‖z‖ ^ 2)⁻¹ * ‖z + 1‖⁻¹) w‖ ≤
    4 * nearPole w + 45 * radialTail w
  have poleNonnegative : 0 ≤ nearPole w :=
    Set.indicator_nonneg (fun _ _ => Real.rpow_nonneg (norm_nonneg _) _) _
  have tailNonnegative : 0 ≤ radialTail w := Real.rpow_nonneg (by positivity) _
  by_cases inRegion : w ∈ {z : ℂ | 1 / 2 < ‖z‖}
  · rw [Set.indicator_of_mem inRegion, Real.norm_of_nonneg (by positivity)]
    have radiusLower : 1 / 2 < ‖w‖ := inRegion
    by_cases inPoleBall : w ∈ Metric.ball (-1 : ℂ) (1 / 2)
    · have boundedFirstFactor : (‖w‖ ^ 2)⁻¹ ≤ 4 := by
        rw [inv_le_comm₀ (by positivity) (by norm_num)]
        nlinarith
      have poleValue : nearPole w = ‖w + 1‖⁻¹ := by
        change ((Metric.ball (-1 : ℂ) (1 / 2)).indicator
          fun z : ℂ => ‖z - (-1)‖ ^ (-(1 : ℝ))) w = ‖w + 1‖⁻¹
        rw [Set.indicator_of_mem inPoleBall, Real.rpow_neg_one, sub_neg_eq_add]
      calc
        (‖w‖ ^ 2)⁻¹ * ‖w + 1‖⁻¹ ≤ 4 * nearPole w := by
          rw [poleValue]
          exact mul_le_mul_of_nonneg_right boundedFirstFactor (by positivity)
        _ ≤ _ := le_add_of_nonneg_right (by positivity)
    · have poleDistanceLower : (1 / 2 : ℝ) ≤ ‖w + 1‖ := by
        simpa [Metric.mem_ball, dist_eq_norm] using inPoleBall
      have triangle : ‖w‖ ≤ ‖w + 1‖ + 1 := by
        calc
          ‖w‖ = ‖(w + 1) + (-1)‖ := by simp
          _ ≤ ‖w + 1‖ + ‖(-1 : ℂ)‖ := norm_add_le _ _
          _ = _ := by simp
      have radialValue : radialTail w = ((1 + ‖w‖) ^ 3)⁻¹ := by
        change (1 + ‖w‖) ^ (-(3 : ℝ)) = _
        rw [Real.rpow_neg (by positivity)]
        norm_cast
      calc
        (‖w‖ ^ 2)⁻¹ * ‖w + 1‖⁻¹ ≤ 45 * radialTail w := by
          rw [radialValue]
          exact inverseProductLeCubicTail radiusLower.le poleDistanceLower triangle
        _ ≤ _ := le_add_of_nonneg_left (by positivity)
  · rw [Set.indicator_of_notMem inRegion, norm_zero]
    positivity

end ComplexOuterKernelIntegrability
