import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Notes.BoundedVariationShift.Proof

/-!
Project zeros, P.M24973:14–196. A half-period shift reverses the oscillation.
The bounded-variation estimate pays for the shared interior. The two
end strips have the same upper bound, and their normalized weights sum to one.
-/

open Complex MeasureTheory Set

namespace LaplaceHalfWaveTeaching

-- Project zeros · P.M05692 · lines 14–15 · w293982
noncomputable def truncatedLaplace (T : ℝ) (F : ℝ → ℝ) (z : ℂ) : ℂ :=
  ∫ u in (0 : ℝ)..T, (F u : ℂ) * cexp (z * u)

private theorem normWeightedExp (a t x y : ℝ) :
    ‖(y : ℂ) * cexp ((a + t * I) * x)‖ = |y| * Real.exp (a * x) := by
  simp [Complex.norm_exp]

private theorem boundedIntervalIntegrable {E : Type*} [NormedAddCommGroup E]
    {l r M : ℝ} (ordered : l ≤ r) {g : ℝ → E} (measurableG : AEStronglyMeasurable g volume)
    (bound : ∀ x ∈ Icc l r, ‖g x‖ ≤ M) : IntervalIntegrable g volume l r := by
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le ordered]
  exact Measure.integrableOn_of_bounded (M := M) measure_Icc_lt_top.ne measurableG
    ((ae_restrict_iff' measurableSet_Icc).2 (Filter.Eventually.of_forall bound))

private theorem weightedIntegralSplit {T h : ℝ} {g : ℝ → ℂ} (hNonneg : 0 ≤ h) (hLe : h ≤ T)
    (integrableG : IntervalIntegrable g volume 0 T) (q : ℂ) :
    ((1 + q) * (∫ x in (0 : ℝ)..T, g x) =
      (∫ x in (0 : ℝ)..h, g x) +
        (∫ x in h..T, g x + q * g (x - h)) +
        q * (∫ x in T..(T + h), g (x - h))) ∧
      IntervalIntegrable (fun x => g x + q * g (x - h)) volume h T := by
  have tNonneg := hNonneg.trans hLe
  have leftInt : IntervalIntegrable g volume 0 h := integrableG.mono_set (by
    rw [uIcc_of_le hNonneg, uIcc_of_le tNonneg]
    exact Icc_subset_Icc le_rfl hLe)
  have middleInt : IntervalIntegrable g volume h T := integrableG.mono_set (by
    rw [uIcc_of_le hLe, uIcc_of_le tNonneg]
    exact Icc_subset_Icc hNonneg le_rfl)
  have translatedInt : IntervalIntegrable (fun x => g (x - h)) volume h (T + h) := by
    simpa only [zero_add] using integrableG.comp_sub_right h
  have rightOrder : T ≤ T + h := le_add_of_nonneg_right hNonneg
  have wholeOrder : h ≤ T + h := hLe.trans rightOrder
  have translatedMiddle : IntervalIntegrable (fun x => g (x - h)) volume h T :=
    translatedInt.mono_set (by
      rw [uIcc_of_le hLe, uIcc_of_le wholeOrder]
      exact Icc_subset_Icc le_rfl rightOrder)
  have translatedRight : IntervalIntegrable (fun x => g (x - h)) volume T (T + h) :=
    translatedInt.mono_set (by
      rw [uIcc_of_le rightOrder, uIcc_of_le wholeOrder]
      exact Icc_subset_Icc hLe le_rfl)
  have splitG := intervalIntegral.integral_add_adjacent_intervals leftInt middleInt
  have splitShift := intervalIntegral.integral_add_adjacent_intervals translatedMiddle translatedRight
  have sameIntegral : (∫ x in h..(T + h), g (x - h)) = ∫ x in (0 : ℝ)..T, g x := by
    simp only [intervalIntegral.integral_comp_sub_right, sub_self, add_sub_cancel_right]
  have addTogether : (∫ x in h..T, g x + q * g (x - h)) =
      (∫ x in h..T, g x) + q * (∫ x in h..T, g (x - h)) := by
    rw [intervalIntegral.integral_add middleInt (translatedMiddle.const_mul q),
      intervalIntegral.integral_const_mul]
  refine ⟨?_, middleInt.add (translatedMiddle.const_mul q)⟩
  linear_combination (-1 : ℂ) * splitG - addTogether - q * splitShift - q * sameIntegral

private theorem combineBoundaryBounds {q B D : ℝ} (qNonneg : 0 ≤ q) (dNonneg : 0 ≤ D)
    {J left middle right : ℂ}
    (split : (1 + (q : ℂ)) * J = left + middle + (q : ℂ) * right)
    (leftBound : ‖left‖ ≤ B) (middleBound : ‖middle‖ ≤ D) (rightBound : ‖right‖ ≤ B) :
    ‖J‖ ≤ B + D := by
  have multiplierNorm : ‖1 + (q : ℂ)‖ = 1 + q := by
    rw [show (1 : ℂ) + (q : ℂ) = (((1 + q : ℝ) : ℂ)) by push_cast; ring,
      Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
  have sumBound :
      ‖left + middle + (q : ℂ) * right‖ ≤ ‖left‖ + ‖middle‖ + ‖(q : ℂ) * right‖ :=
    norm_add₃_le
  rw [← split, norm_mul, multiplierNorm, norm_mul, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg qNonneg] at sumBound
  have scaled :
      (1 + q) * ‖J‖ ≤ (1 + q) * (B + D) := calc
    _ ≤ ‖left‖ + ‖middle‖ + q * ‖right‖ := sumBound
    _ ≤ B + D + q * B :=
      add_le_add (add_le_add leftBound middleBound) (mul_le_mul_of_nonneg_left rightBound qNonneg)
    _ ≤ _ := by nlinarith [mul_nonneg qNonneg dNonneg]
  exact le_of_mul_le_mul_left scaled (by linarith)

private theorem halfWavePhase {t h : ℝ} (phase : t * h = Real.pi ∨ t * h = -Real.pi) :
    cexp (-((t : ℂ) * (h : ℂ)) * I) = -1 := by
  have castProduct : (t : ℂ) * (h : ℂ) = ((t * h : ℝ) : ℂ) := by push_cast; ring
  rcases phase with sign | sign <;> rw [castProduct, sign] <;>
    simp [Complex.exp_neg, Complex.exp_pi_mul_I]

private theorem halfWaveIntegralLe {T h a t B E : ℝ} (hPos : 0 < h) (hLe : h ≤ T)
    (phase : t * h = Real.pi ∨ t * h = -Real.pi) (bNonneg : 0 ≤ B) (eNonneg : 0 ≤ E)
    {F : ℝ → ℝ} (measurableF : Measurable F) (bv : BoundedVariationOn F (Icc 0 T))
    (functionBound : ∀ x ∈ Icc 0 T, |F x| ≤ B)
    (weightBound : ∀ x ∈ Icc 0 T, Real.exp (a * x) ≤ E) :
    ‖truncatedLaplace T F (a + t * I)‖ ≤ B * E * h + E * (h * (eVariationOn F (Icc 0 T)).toReal) := by
  let g : ℝ → ℂ := fun x => (F x : ℂ) * cexp ((a + t * I) * x)
  let q : ℝ := Real.exp (a * h)
  let V := (eVariationOn F (Icc 0 T)).toReal
  have normG : ∀ x ∈ Icc 0 T, ‖g x‖ ≤ B * E := by
    intro x hx
    dsimp only [g]
    rw [normWeightedExp]
    exact mul_le_mul (functionBound x hx) (weightBound x hx) (Real.exp_pos _).le bNonneg
  have gInt : IntervalIntegrable g volume 0 T :=
    boundedIntervalIntegrable (hPos.le.trans hLe) (by dsimp only [g]; fun_prop) normG
  have overlapCancellation (x : ℝ) :
      g x + (q : ℂ) * g (x - h) =
        ((F x - F (x - h) : ℝ) : ℂ) * cexp ((a + t * I) * x) := by
    have oppositeWeight :
        (q : ℂ) * cexp ((a + t * I) * ((x - h : ℝ) : ℂ)) = -cexp ((a + t * I) * x) := by
      rw [show (q : ℂ) = cexp ((a : ℂ) * (h : ℂ)) by simp only [q, Complex.ofReal_exp, Complex.ofReal_mul],
        ← Complex.exp_add,
        show (a : ℂ) * h + (a + t * I) * ((x - h : ℝ) : ℂ) =
          (a + t * I) * x + (-((t : ℂ) * h) * I) by push_cast; ring,
        Complex.exp_add, halfWavePhase phase, mul_neg_one]
    dsimp only [g]
    push_cast at oppositeWeight ⊢
    linear_combination (F (x - h) : ℂ) * oppositeWeight
  have differenceInt : IntervalIntegrable (fun x => |F x - F (x - h)| * E) volume h T := by
    refine boundedIntervalIntegrable (M := (B + B) * E) hLe (by fun_prop) ?_
    intro x hx
    have xIn : x ∈ Icc 0 T := ⟨hPos.le.trans hx.1, hx.2⟩
    have minusIn : x - h ∈ Icc 0 T := ⟨sub_nonneg.mpr hx.1, (sub_le_self _ hPos.le).trans hx.2⟩
    rw [Real.norm_eq_abs, abs_mul, abs_abs, abs_of_nonneg eNonneg]
    refine mul_le_mul_of_nonneg_right ?_ eNonneg
    have left := abs_le.1 (functionBound x xIn)
    have right := abs_le.1 (functionBound (x - h) minusIn)
    exact abs_le.2 ⟨by linarith, by linarith⟩
  obtain ⟨split, overlapInt⟩ := weightedIntegralSplit hPos.le hLe gInt (q : ℂ)
  have overlapBound :
      ‖∫ x in h..T, g x + (q : ℂ) * g (x - h)‖ ≤ E * (h * V) := calc
    _ ≤ ∫ x in h..T, ‖g x + (q : ℂ) * g (x - h)‖ :=
      intervalIntegral.norm_integral_le_integral_norm hLe
    _ ≤ ∫ x in h..T, |F x - F (x - h)| * E := by
      refine intervalIntegral.integral_mono_on hLe overlapInt.norm differenceInt ?_
      intro x hx
      rw [overlapCancellation, normWeightedExp]
      exact mul_le_mul_of_nonneg_left (weightBound x ⟨hPos.le.trans hx.1, hx.2⟩) (abs_nonneg _)
    _ = E * (∫ x in h..T, |F x - F (x - h)|) := by
      rw [intervalIntegral.integral_mul_const, mul_comm]
    _ ≤ E * (h * V) := mul_le_mul_of_nonneg_left
      (VariationTranslationTeaching.integralAbsSubShiftLeVariation hPos hLe measurableF bv) eNonneg
  have headBound : ‖∫ x in (0 : ℝ)..h, g x‖ ≤ B * E * h := by
    have cap := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := h)
      (C := B * E) (f := g) fun x hx => by
        rw [uIoc_of_le hPos.le] at hx
        exact normG x ⟨hx.1.le, hx.2.trans hLe⟩
    simpa only [sub_zero, abs_of_pos hPos] using cap
  have tailBound : ‖∫ x in T..(T + h), g (x - h)‖ ≤ B * E * h := by
    have order : T ≤ T + h := le_add_of_nonneg_right hPos.le
    have cap := intervalIntegral.norm_integral_le_of_norm_le_const (a := T) (b := T + h)
      (C := B * E) (f := fun x => g (x - h)) fun x hx => by
        rw [uIoc_of_le order] at hx
        exact normG (x - h) ⟨by linarith [hx.1], by linarith [hx.2]⟩
    simpa only [add_sub_cancel_left, abs_of_pos hPos] using cap
  have overlapNonneg : 0 ≤ E * (h * V) :=
    mul_nonneg eNonneg (mul_nonneg hPos.le ENNReal.toReal_nonneg)
  exact combineBoundaryBounds (Real.exp_pos _).le overlapNonneg
    split headBound overlapBound tailBound

private theorem halfPeriodSign {t : ℝ} (absPos : 0 < |t|) :
    t * (Real.pi / |t|) = Real.pi ∨ t * (Real.pi / |t|) = -Real.pi := by
  rcases le_or_gt 0 t with nonneg | negative
  · have positive : 0 < t := by simpa only [abs_of_nonneg nonneg] using absPos
    left
    rw [abs_of_pos positive, mul_div_assoc', div_eq_iff positive.ne']
    ring
  · right
    rw [abs_of_neg negative, mul_div_assoc', div_eq_iff (by linarith)]
    ring

-- Project zeros · P.M24973 · lines 14–196 · w633114 · adapted
theorem laplaceDecayOnStrip {T : ℝ} (tPos : 0 < T) {F : ℝ → ℝ} (measurableF : Measurable F)
    (bv : BoundedVariationOn F (Icc 0 T)) (a₁ a₂ : ℝ) :
    ∃ C : ℝ, ∀ a t : ℝ, a₁ ≤ a → a ≤ a₂ → ‖truncatedLaplace T F (a + t * I)‖ ≤ C / (1 + |t|) := by
  let V := (eVariationOn F (Icc 0 T)).toReal
  let B := |F 0| + V
  let A := |a₁| + |a₂|
  let E := Real.exp (A * T)
  let cutoff := 1 + Real.pi / T
  let low := B * E * T
  let high := B * E + E * V
  have vNonneg : 0 ≤ V := ENNReal.toReal_nonneg
  have bNonneg : 0 ≤ B := add_nonneg (abs_nonneg _) vNonneg
  have eNonneg : 0 ≤ E := (Real.exp_pos _).le
  have lowNonneg : 0 ≤ low := mul_nonneg (mul_nonneg bNonneg eNonneg) tPos.le
  have highNonneg : 0 ≤ high := add_nonneg (mul_nonneg bNonneg eNonneg) (mul_nonneg eNonneg vNonneg)
  refine ⟨max (low * (1 + cutoff)) (2 * Real.pi * high), ?_⟩
  intro a t aLo aHi
  have functionBound : ∀ x ∈ Icc 0 T, |F x| ≤ B := by
    intro x hx
    have variationDistance := eVariationOn.edist_le F hx (show (0 : ℝ) ∈ Icc 0 T from ⟨le_rfl, tPos.le⟩)
    rw [edist_dist] at variationDistance
    have distanceBound : dist (F x) (F 0) ≤ V := (ENNReal.ofReal_le_iff_le_toReal bv).1 variationDistance
    rw [Real.dist_eq] at distanceBound
    have triangle := abs_sub_abs_le_abs_sub (F x) (F 0)
    dsimp only [B]
    linarith
  have aBound : |a| ≤ A := by
    dsimp only [A]
    have left := neg_abs_le a₁
    have right := le_abs_self a₂
    exact abs_le.2 ⟨by linarith [abs_nonneg a₂], by linarith [abs_nonneg a₁]⟩
  have weightBound : ∀ x ∈ Icc 0 T, Real.exp (a * x) ≤ E := by
    intro x hx
    apply Real.exp_le_exp.2
    exact (mul_le_mul_of_nonneg_right (le_abs_self a) hx.1).trans
      (mul_le_mul aBound hx.2 hx.1 (add_nonneg (abs_nonneg _) (abs_nonneg _)))
  have denominatorPos : 0 < 1 + |t| := by positivity
  by_cases small : |t| ≤ cutoff
  · have trivialBound : ‖truncatedLaplace T F (a + t * I)‖ ≤ low := by
      have estimate := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := T)
        (C := B * E) (f := fun x => (F x : ℂ) * cexp ((a + t * I) * x)) fun x hx => by
          rw [uIoc_of_le tPos.le] at hx
          rw [normWeightedExp]
          exact mul_le_mul (functionBound x ⟨hx.1.le, hx.2⟩)
            (weightBound x ⟨hx.1.le, hx.2⟩) (Real.exp_pos _).le bNonneg
      simpa only [truncatedLaplace, low, sub_zero, abs_of_pos tPos] using estimate
    calc
      _ ≤ low := trivialBound
      _ ≤ low * (1 + cutoff) / (1 + |t|) := by
        rw [le_div_iff₀ denominatorPos]
        exact mul_le_mul_of_nonneg_left (by linarith) lowNonneg
      _ ≤ _ := div_le_div_of_nonneg_right (le_max_left _ _) denominatorPos.le
  · have big := lt_of_not_ge small
    have absLarge : 1 < |t| := by
      dsimp only [cutoff] at big
      linarith [div_pos Real.pi_pos tPos]
    have absPos : 0 < |t| := by linarith
    have hPos : 0 < Real.pi / |t| := div_pos Real.pi_pos absPos
    have hLe : Real.pi / |t| ≤ T := by
      have changeSides : Real.pi / T < |t| := by dsimp only [cutoff] at big; linarith
      exact (div_le_iff₀ absPos).2 (by linarith [(div_lt_iff₀ tPos).1 changeSides])
    calc
      _ ≤ B * E * (Real.pi / |t|) + E * ((Real.pi / |t|) * V) :=
        halfWaveIntegralLe hPos hLe (halfPeriodSign absPos) bNonneg eNonneg
          measurableF bv functionBound weightBound
      _ = Real.pi * high / |t| := by dsimp only [high]; ring
      _ ≤ 2 * Real.pi * high / (1 + |t|) := by
        rw [div_le_div_iff₀ absPos denominatorPos]
        nlinarith [mul_nonneg (mul_nonneg Real.pi_pos.le highNonneg)
          (by linarith : 0 ≤ |t| - 1)]
      _ ≤ _ := div_le_div_of_nonneg_right (le_max_right _ _) denominatorPos.le

end LaplaceHalfWaveTeaching
