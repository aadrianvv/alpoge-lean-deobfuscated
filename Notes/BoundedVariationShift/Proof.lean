import Mathlib.Topology.EMetricSpace.BoundedVariation
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Topology.EMetricSpace.VariationOnFromTo

/-!
Project zeros, P.M16279:11–60. Bound the mean absolute change under a
translation by the length of the shift times the total variation.
-/

open MeasureTheory Set

namespace VariationTranslationTeaching

private theorem monotoneIntervalIntegrable {T : ℝ} {v : ℝ → ℝ}
    (monotoneV : MonotoneOn v (Icc 0 T)) {a b : ℝ}
    (aIn : a ∈ Icc 0 T) (bIn : b ∈ Icc 0 T) :
    IntervalIntegrable v volume a b :=
  (monotoneV.mono (uIcc_subset_Icc aIn bIn)).intervalIntegrable

private theorem shiftedIntervalIntegrable {f : ℝ → ℝ} {T h : ℝ}
    (integrableF : IntervalIntegrable f volume 0 (T - h)) :
    IntervalIntegrable (fun x => f (x - h)) volume h T := by
  simpa only [zero_add, sub_add_cancel] using integrableF.comp_sub_right h

/-- After translating the second integral, the common part cancels.
Only the two end strips of length `h` contribute. -/
private theorem monotoneShiftBound {T h : ℝ} (hNonneg : 0 ≤ h) (hLe : h ≤ T)
    {v : ℝ → ℝ} (monotoneV : MonotoneOn v (Icc 0 T)) :
    (∫ x in h..T, v x - v (x - h)) ≤ h * (v T - v 0) := by
  have tNonneg : 0 ≤ T := hNonneg.trans hLe
  have zeroIn : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, tNonneg⟩
  have hIn : h ∈ Icc 0 T := ⟨hNonneg, hLe⟩
  have tIn : T ∈ Icc 0 T := ⟨tNonneg, le_rfl⟩
  have gapIn : T - h ∈ Icc 0 T := ⟨sub_nonneg.mpr hLe, sub_le_self _ hNonneg⟩
  have integrableV {a b : ℝ} (ha : a ∈ Icc 0 T) (hb : b ∈ Icc 0 T) :=
    monotoneIntervalIntegrable monotoneV ha hb
  have shift : (∫ x in h..T, v (x - h)) = ∫ x in (0 : ℝ)..(T - h), v x := by
    simpa only [sub_self] using intervalIntegral.integral_comp_sub_right (f := v) (a := h) (b := T) h
  have boundaryIdentity :
      (∫ x in h..T, v x - v (x - h)) =
        (∫ x in (T - h)..T, v x) - (∫ x in (0 : ℝ)..h, v x) := by
    rw [intervalIntegral.integral_sub (integrableV hIn tIn)
      (shiftedIntervalIntegrable (integrableV zeroIn gapIn)), shift]
    linarith [intervalIntegral.integral_add_adjacent_intervals
        (integrableV zeroIn hIn) (integrableV hIn tIn),
      intervalIntegral.integral_add_adjacent_intervals
        (integrableV zeroIn gapIn) (integrableV gapIn tIn)]
  have firstStrip : h * v 0 ≤ ∫ x in (0 : ℝ)..h, v x := by
    have comparison := intervalIntegral.integral_mono_on hNonneg
      (intervalIntegrable_const (c := v 0)) (integrableV zeroIn hIn)
      (fun x hx => monotoneV zeroIn ⟨hx.1, hx.2.trans hLe⟩ hx.1)
    simpa using comparison
  have lastStrip : (∫ x in (T - h)..T, v x) ≤ h * v T := by
    have comparison := intervalIntegral.integral_mono_on gapIn.2
      (integrableV gapIn tIn) (intervalIntegrable_const (c := v T))
      (fun x hx => monotoneV ⟨gapIn.1.trans hx.1, hx.2⟩ tIn hx.2)
    simpa using comparison
  rw [boundaryIdentity, mul_sub]
  exact sub_le_sub lastStrip firstStrip

-- Project zeros · P.M16279 · lines 11–60 · w706139 · adapted
theorem integralAbsSubShiftLeVariation {T h : ℝ} (hPos : 0 < h) (hLe : h ≤ T)
    {f : ℝ → ℝ} (_measurableF : Measurable f) (bounded : BoundedVariationOn f (Icc 0 T)) :
    (∫ x in h..T, |f x - f (x - h)|) ≤ h * (eVariationOn f (Icc 0 T)).toReal := by
  let s := Icc (0 : ℝ) T
  have zeroIn : (0 : ℝ) ∈ s := ⟨le_rfl, hPos.le.trans hLe⟩
  have hIn : h ∈ s := ⟨hPos.le, hLe⟩
  have tIn : T ∈ s := ⟨hPos.le.trans hLe, le_rfl⟩
  have gapIn : T - h ∈ s := ⟨sub_nonneg.mpr hLe, sub_le_self _ hPos.le⟩
  let v := variationOnFromTo f s 0
  have localBV := bounded.locallyBoundedVariationOn
  have monotoneV : MonotoneOn v s := variationOnFromTo.monotoneOn localBV zeroIn
  have monotoneAdd : MonotoneOn (v + f) s :=
    variationOnFromTo.add_self_monotoneOn localBV zeroIn
  have integrableV {a b : ℝ} (ha : a ∈ s) (hb : b ∈ s) :=
    monotoneIntervalIntegrable monotoneV ha hb
  -- Subtract two monotone functions instead of invoking a global
  -- measurability assumption to dominate the translated differences.
  have integrableF {a b : ℝ} (ha : a ∈ s) (hb : b ∈ s) : IntervalIntegrable f volume a b := by
    convert (monotoneIntervalIntegrable monotoneAdd ha hb).sub (integrableV ha hb) using 1
    funext x
    simp only [Pi.add_apply, add_sub_cancel_left]
  have absIntegrable : IntervalIntegrable (fun x => |f x - f (x - h)|) volume h T :=
    ((integrableF hIn tIn).sub (shiftedIntervalIntegrable (integrableF zeroIn gapIn))).abs
  have diffIntegrable : IntervalIntegrable (fun x => v x - v (x - h)) volume h T :=
    (integrableV hIn tIn).sub (shiftedIntervalIntegrable (integrableV zeroIn gapIn))
  have variationControlsChange : ∀ x ∈ Icc h T, |f x - f (x - h)| ≤ v x - v (x - h) := by
    intro x hx
    have xIn : x ∈ s := ⟨hPos.le.trans hx.1, hx.2⟩
    have shiftedIn : x - h ∈ s := ⟨sub_nonneg.mpr hx.1, (sub_le_self _ hPos.le).trans hx.2⟩
    exact variationOnFromTo.abs_sub_le_sub_of_le localBV zeroIn shiftedIn xIn
      (sub_le_self _ hPos.le)
  have initVariation : v 0 = 0 := variationOnFromTo.self f s 0
  have endVariation : v T = (eVariationOn f s).toReal := by
    rw [show v T = variationOnFromTo f s 0 T from rfl,
      variationOnFromTo.eq_of_le f s tIn.1, show Icc 0 T = s from rfl, inter_self]
  calc
    _ ≤ (∫ x in h..T, v x - v (x - h)) :=
      intervalIntegral.integral_mono_on hLe absIntegrable diffIntegrable variationControlsChange
    _ ≤ h * (v T - v 0) := monotoneShiftBound hPos.le hLe monotoneV
    _ = _ := by rw [initVariation, sub_zero, endVariation]

end VariationTranslationTeaching
