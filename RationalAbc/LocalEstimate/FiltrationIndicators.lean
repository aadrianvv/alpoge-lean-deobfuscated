import RationalAbc.LocalEstimate.FiltrationOperations

/-!
# Recovering a filtration from its pairings with indicators

Write 1_S for the filtration with levels 0 and 1 determined by a lattice
element S. P.M71103 evaluates the cone pairing of 1_S and 1_T as the
value of S ⊓ T. For levels supported in [−R,R], pairing x with y amounts
to integrating the pairing of 1_(x.step a) with y over that interval,
then subtracting R times the first moment of y.

P.M03773 removes the boundedness assumption. For a ≤ 0, subtract the
first moment inside the integrand. The signed step function then has
integral s and absolute integral |s| for the first coordinate s of the
joint measure. Integrability of the coordinate product allows Fubini.

P.M81167 fixes x and a level a. Among all lattice elements S, maximize
the pairing of 1_S with x minus a times the value of S. The step x.step a
attains the maximum, and every maximizer lies below it. This determines
the step even when the maximizer is not unique.
-/

noncomputable section
namespace RationalAbcReading.LocalGeometry
open RationalAbcReading.Lifts

-- Project 11 · P.M71103
section
open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
namespace LinearSystems

namespace LatticeFiltration

open MetricCone
variable {L : Type*} [CompleteValuedLattice L]

theorem jointMeasure_translate (x y : LatticeFiltration L) (c : ℝ) :
    jointMeasure (x.translate c) y = (jointMeasure x y).map fun p => (p.1 + c, p.2) :=
  jointMeasure_unique _ _ fun a b => by
    rw [map_measureReal_apply (by fun_prop) (measurableSet_Ici.prod measurableSet_Ici), step_translate, ← jointMeasure_Ici_prod_Ici]
    congr 1
    ext p
    simp [Prod.le_def]

private theorem measurable_if_le_fst (a : ℝ) {f g : ℝ × ℝ → ℝ} (hf : Measurable f) (hg : Measurable g) :
    Measurable fun p : ℝ × ℝ => if a ≤ p.1 then f p else g p :=
  Measurable.ite (measurableSet_le measurable_const measurable_fst) hf hg

theorem jointMeasure_indicator_step (x y : LatticeFiltration L) (a : ℝ) :
    jointMeasure (indicatorFiltration (x.step a)) y = (jointMeasure x y).map fun p => (if a ≤ p.1 then 1 else 0, p.2) :=
  jointMeasure_unique _ _ fun c b => by
    rw [map_measureReal_apply ((measurable_if_le_fst a measurable_const measurable_const).prodMk measurable_snd)
      (measurableSet_Ici.prod measurableSet_Ici)]
    rcases le_or_gt c 0 with h₀ | h₀
    · rw [step_indicator_of_nonpos _ h₀, top_inf_eq, ← jointMeasure_univ_prod_Ici x y]
      congr 1
      ext p
      by_cases h : a ≤ p.1 <;> simp [h, h₀, h₀.trans zero_le_one]
    rcases le_or_gt c 1 with h₁ | h₁
    · rw [step_indicator_of_pos_le_one _ h₀ h₁, ← jointMeasure_Ici_prod_Ici]
      congr 1
      ext p
      by_cases h : a ≤ p.1 <;> simp [h, h₀.not_ge, h₁, Prod.le_def]
    · rw [step_indicator_of_one_lt _ h₁, bot_inf_eq, CompleteValuedLattice.val_bot, ← measureReal_empty (μ := jointMeasure x y)]
      congr 1
      ext p
      by_cases h : a ≤ p.1 <;> simp [h, h₀.not_ge, h₁.not_ge]

theorem firstMoment_eq_integral_fst (x y : LatticeFiltration L) : x.firstMoment = ∫ p, p.1 ∂jointMeasure x y := by
  rw [firstMoment, ← map_fst_jointMeasure x y, integral_map measurable_fst.aemeasurable (by fun_prop)]

theorem firstMoment_eq_integral_snd (x y : LatticeFiltration L) : y.firstMoment = ∫ p, p.2 ∂jointMeasure x y := by
  rw [firstMoment, ← map_snd_jointMeasure x y, integral_map measurable_snd.aemeasurable (by fun_prop)]

theorem integrable_fst (x y : LatticeFiltration L) : Integrable (fun p : ℝ × ℝ => p.1) (jointMeasure x y) :=
  (memLp_fst_jointMeasure x y).integrable one_le_two

theorem integrable_snd (x y : LatticeFiltration L) : Integrable (fun p : ℝ × ℝ => p.2) (jointMeasure x y) :=
  (memLp_snd_jointMeasure x y).integrable one_le_two

theorem integrable_fst_mul_snd (x y : LatticeFiltration L) : Integrable (fun p : ℝ × ℝ => p.1 * p.2) (jointMeasure x y) :=
  (memLp_fst_jointMeasure x y).integrable_mul (memLp_snd_jointMeasure x y)

theorem coneInner_translate_left (x y : LatticeFiltration L) (c : ℝ) : coneInner (x.translate c) y = coneInner x y + c * y.firstMoment := by
  rw [coneInner_eq_integral, coneInner_eq_integral, jointMeasure_translate, integral_map (by fun_prop) (by fun_prop), firstMoment_eq_integral_snd x y, ← integral_const_mul,
    ← integral_add (integrable_fst_mul_snd x y) ((integrable_snd x y).const_mul c)]
  simp only [add_mul]

theorem coneInner_translate_right (x y : LatticeFiltration L) (c : ℝ) : coneInner x (y.translate c) = coneInner x y + c * x.firstMoment := by
  rw [coneInner_comm, coneInner_translate_left, coneInner_comm]

theorem zero_translate_eq_const (c : ℝ) : (0 : LatticeFiltration L).translate c = const c := by
  ext a; simp [step_zero, step_const]

theorem coneInner_const (c : ℝ) (y : LatticeFiltration L) : coneInner (const c) y = c * y.firstMoment := by
  rw [← zero_translate_eq_const, coneInner_translate_left, coneInner_zero_left, zero_add]

theorem firstMoment_translate (x : LatticeFiltration L) (c : ℝ) : (x.translate c).firstMoment = x.firstMoment + c * totalValue L := by
  rw [firstMoment_eq_integral_fst _ x, jointMeasure_translate, integral_map (by fun_prop) (by fun_prop), firstMoment_eq_integral_fst x x,
    integral_add (integrable_fst x x) (integrable_const c), integral_const, jointMeasure_univ, smul_eq_mul, mul_comm]

theorem firstMoment_zero : (0 : LatticeFiltration L).firstMoment = 0 := by
  simpa [coneInner_zero_right] using (coneInner_const (L := L) 1 0).symm

theorem firstMoment_const (c : ℝ) : (const c : LatticeFiltration L).firstMoment = c * totalValue L := by
  rw [← zero_translate_eq_const, firstMoment_translate, firstMoment_zero, zero_add]

theorem firstMoment_smul (t : ℝ≥0) (x : LatticeFiltration L) : (t • x).firstMoment = t * x.firstMoment := by
  simpa [coneInner_const] using coneInner_smul_right t (const 1) x

theorem coneInner_indicator_step (x y : LatticeFiltration L) (a : ℝ) : coneInner (indicatorFiltration (x.step a)) y = ∫ p, (if a ≤ p.1 then p.2 else 0) ∂jointMeasure x y := by
  rw [coneInner_eq_integral, jointMeasure_indicator_step, integral_map
    ((measurable_if_le_fst a measurable_const measurable_const).prodMk measurable_snd).aemeasurable (by fun_prop)]
  simp only [ite_mul, one_mul, zero_mul]

theorem step_indicator_one (S : L) : (indicatorFiltration S).step 1 = S := step_indicator_of_pos_le_one S one_pos le_rfl

theorem coneInner_indicator_step_indicator_step (x y : LatticeFiltration L) (a b : ℝ) :
    coneInner (indicatorFiltration (x.step a)) (indicatorFiltration (y.step b)) = val (x.step a ⊓ y.step b) := by
  have hm : Measurable fun p : ℝ × ℝ => (p.2, if a ≤ p.1 then (1 : ℝ) else 0) :=
    measurable_snd.prodMk (measurable_if_le_fst a measurable_const measurable_const)
  have law : jointMeasure y (indicatorFiltration (x.step a)) = (jointMeasure x y).map fun p => (p.2, if a ≤ p.1 then 1 else 0) := by
    rw [jointMeasure_swap, jointMeasure_indicator_step, Measure.map_map measurable_swap
      ((measurable_if_le_fst a measurable_const measurable_const).prodMk measurable_snd)]
    rfl
  rw [coneInner_comm, coneInner_indicator_step, law, integral_map hm.aemeasurable
    (measurable_if_le_fst b measurable_snd measurable_const).aestronglyMeasurable, ← jointMeasure_Ici_prod_Ici,
    ← integral_indicator_one (measurableSet_Ici.prod measurableSet_Ici)]
  congr 1
  ext p
  by_cases h : a ≤ p.1 <;> by_cases h' : b ≤ p.2 <;> simp [indicator, h, h', Prod.le_def]

theorem coneInner_indicator_indicator (S T : L) : coneInner (indicatorFiltration S) (indicatorFiltration T) = val (S ⊓ T) := by
  simpa only [step_indicator_one] using coneInner_indicator_step_indicator_step (indicatorFiltration S) (indicatorFiltration T) 1 1

theorem indicator_top : indicatorFiltration (⊤ : L) = const 1 := by
  ext a; simp only [step_indicator, step_const]; split_ifs with h h' <;> first | rfl | linarith

theorem indicator_bot : indicatorFiltration (⊥ : L) = 0 := by
  ext a; simp only [step_indicator, step_zero, ite_self]

theorem firstMoment_indicator (S : L) : (indicatorFiltration S).firstMoment = val S := by
  simpa [indicator_top, coneInner_const] using coneInner_indicator_indicator ⊤ S

theorem coneNorm_indicator_sq (S : L) : coneNorm (indicatorFiltration S) ^ 2 = val S := by rw [← coneInner_self, coneInner_indicator_indicator, inf_idem]

theorem coneNorm_sq_eq_integral (x : LatticeFiltration L) : coneNorm x ^ 2 = ∫ a, a ^ 2 ∂x.distribution := by
  have diag : jointMeasure x x = x.distribution.map fun a => (a, a) := jointMeasure_unique _ _ fun a b => by
    rw [map_measureReal_apply (by fun_prop) (measurableSet_Ici.prod measurableSet_Ici), ← x.anti.map_sup, ← distribution_Ici]
    congr 1
    ext p
    simp
  rw [← coneInner_self, coneInner_eq_integral, diag, integral_map (by fun_prop) (by fun_prop)]
  simp only [sq]

theorem distribution_mapPreserving {L' : Type*} [CompleteValuedLattice L'] (f : L →o L') (hVal) (ht) (x : LatticeFiltration L) : (mapPreserving f hVal ht x).distribution = x.distribution :=
  distribution_eq_of_tail _ fun a => by rw [distribution_Ici, step_map, hVal]

theorem firstMoment_mapPreserving {L' : Type*} [CompleteValuedLattice L'] (f : L →o L') (hVal) (ht) (x : LatticeFiltration L) :
    (mapPreserving f hVal ht x).firstMoment = x.firstMoment := by rw [firstMoment, distribution_mapPreserving, firstMoment]

theorem dist_mapPreserving {L' : Type*} [CompleteValuedLattice L'] (f : L →o L') (hVal) (ht) (hi : ∀ a b, f (a ⊓ b) = f a ⊓ f b)
    (x y : LatticeFiltration L) : dist (mapPreserving f hVal ht x) (mapPreserving f hVal ht y) = dist x y := by
  simp only [dist_eq_sqrt_integral, shiftedRelativeIntegral, ValuedLattice.rel, step_map, ← hi, hVal]

theorem dist_translate (x y : LatticeFiltration L) (c : ℝ) : dist (x.translate c) (y.translate c) = dist x y := by
  have shift : ∀ (x y : LatticeFiltration L) r, shiftedRelativeIntegral (x.translate c) (y.translate c) r = shiftedRelativeIntegral x y r := fun x y r => by
    rw [shiftedRelativeIntegral, shiftedRelativeIntegral, ← integral_sub_right_eq_self (fun a => ValuedLattice.rel (x.step a) (y.step (a - r))) c]
    simp only [step_translate, sub_right_comm]
  simp only [dist_eq_sqrt_integral, shift]

theorem ae_mem_Icc_of_steps {x : LatticeFiltration L} {R : ℝ} (h₁ : x.step (-R) = ⊤) (h₂ : ∀ a > R, x.step a = ⊥) :
    ∀ᵐ a ∂x.distribution, a ∈ Icc (-R) R := by
  have low : ∀ᵐ a ∂x.distribution, a ∉ Iio (-R) := by
    refine measure_eq_zero_iff_ae_notMem.1 ((measureReal_eq_zero_iff).1 ?_)
    rw [distribution_Iio, h₁, totalValue, sub_self]
  have high : ∀ᵐ a ∂x.distribution, ∀ q : ℚ, R < q → a ∉ Ici (q : ℝ) := by
    refine ae_all_iff.2 fun q => ?_
    by_cases hq : R < q
    · have : x.distribution (Ici (q : ℝ)) = 0 := (measureReal_eq_zero_iff).1 (by rw [distribution_Ici, h₂ _ hq, CompleteValuedLattice.val_bot])
      filter_upwards [measure_eq_zero_iff_ae_notMem.1 this] with a ha _ using ha
    · exact ae_of_all _ fun a h => absurd h hq
  filter_upwards [low, high] with a ha hb
  refine ⟨not_lt.1 ha, not_lt.1 fun h => ?_⟩
  obtain ⟨q, h₁, h₂⟩ := exists_rat_btwn h
  exact hb q h₁ h₂.le

theorem coneNorm_sq_le_of_steps {x : LatticeFiltration L} {R : ℝ} (h₁ : x.step (-R) = ⊤) (h₂ : ∀ a > R, x.step a = ⊥) :
    coneNorm x ^ 2 ≤ R ^ 2 * totalValue L := by
  rw [coneNorm_sq_eq_integral, ← distribution_univ x, mul_comm, ← smul_eq_mul, ← integral_const]
  refine integral_mono_ae (memLp_two_id x).integrable_sq (integrable_const _) ?_
  filter_upwards [ae_mem_Icc_of_steps h₁ h₂] with a ha using sq_le_sq' ha.1 ha.2

private theorem integrable_on_interval_prod_joint (x y : LatticeFiltration L) (a b : ℝ) :
    Integrable (fun q : ℝ × ℝ × ℝ => if q.1 ≤ q.2.1 then q.2.2 else 0)
      ((volume.restrict (Ioc a b)).prod (jointMeasure x y)) := by
  have bound : Integrable (fun q : ℝ × ℝ × ℝ => q.2.2) ((volume.restrict (Ioc a b)).prod (jointMeasure x y)) :=
    (integrable_snd x y).comp_snd _
  refine bound.mono (Measurable.aestronglyMeasurable ?_) (ae_of_all _ fun q => ?_)
  · exact Measurable.ite (measurableSet_le measurable_fst (by fun_prop)) (by fun_prop) measurable_const
  · split_ifs <;> simp

theorem intervalIntegrable_indicator_step (x y : LatticeFiltration L) (a b : ℝ) :
    IntervalIntegrable (fun c => coneInner (indicatorFiltration (x.step c)) y) volume a b := by
  simp only [coneInner_indicator_step]
  exact ⟨(integrable_on_interval_prod_joint x y a b).integral_prod_left, (integrable_on_interval_prod_joint x y b a).integral_prod_left⟩

-- Integrate the second coordinate over all levels up to the first.
theorem coneInner_eq_intervalIntegral_of_steps {x : LatticeFiltration L} {R : ℝ} (hR : 0 ≤ R) (h₁ : x.step (-R) = ⊤) (h₂ : ∀ a > R, x.step a = ⊥)
    (y : LatticeFiltration L) : coneInner x y = -R * y.firstMoment + ∫ a in -R..R, coneInner (indicatorFiltration (x.step a)) y := by
  have range : ∀ᵐ p ∂jointMeasure x y, p.1 ∈ Icc (-R) R :=
    ae_of_ae_map measurable_fst.aemeasurable (by rw [map_fst_jointMeasure]; exact ae_mem_Icc_of_steps h₁ h₂)
  have inner : ∀ᵐ p ∂jointMeasure x y, ∫ a in Ioc (-R) R, (if a ≤ p.1 then p.2 else 0) = p.1 * p.2 + R * p.2 := by
    filter_upwards [range] with p hp
    have : (fun a => if a ≤ p.1 then p.2 else 0) = (Iic p.1).indicator fun _ => p.2 := by
      ext a; simp [indicator]
    rw [this, setIntegral_indicator measurableSet_Iic, Ioc_inter_Iic, min_eq_right hp.2, setIntegral_const,
      Real.volume_real_Ioc_of_le hp.1, smul_eq_mul]
    ring
  simp only [coneInner_indicator_step]
  rw [intervalIntegral.integral_of_le (by linarith), integral_integral_swap (integrable_on_interval_prod_joint x y (-R) R),
    integral_congr_ae inner, integral_add (integrable_fst_mul_snd x y) ((integrable_snd x y).const_mul R),
    integral_const_mul, ← firstMoment_eq_integral_snd, ← coneInner_eq_integral]
  ring

end LatticeFiltration

end LinearSystems
end

-- Project 11 · P.M03773
section
open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
namespace LinearSystems.LatticeFiltration.IndicatorProof

open MetricCone
variable {L : Type*} [CompleteValuedLattice L]

private def signedStep (s a : ℝ) : ℝ := (if a ≤ s then 1 else 0) - if a ≤ 0 then 1 else 0

private theorem signedStep_eq_indicator_sub (s : ℝ) : signedStep s = fun a => (Ioc 0 s).indicator 1 a - (Ioc s 0).indicator 1 a := by
  funext a
  simp only [signedStep, indicator, mem_Ioc, Pi.one_apply]
  by_cases h₁ : a ≤ s <;> by_cases h₂ : a ≤ 0 <;> simp [h₁, h₂, not_le.1, not_lt.2]

private theorem abs_signedStep (s a : ℝ) : |signedStep s a| = (Ioc 0 s).indicator 1 a + (Ioc s 0).indicator 1 a := by
  simp only [signedStep, indicator, mem_Ioc, Pi.one_apply]
  by_cases h₁ : a ≤ s <;> by_cases h₂ : a ≤ 0 <;> simp [h₁, h₂, not_le.1, not_lt.2]

private theorem integrable_indicator_Ioc (a b : ℝ) : Integrable ((Ioc a b).indicator (1 : ℝ → ℝ)) :=
  (integrableOn_const measure_Ioc_lt_top.ne).integrable_indicator measurableSet_Ioc

private theorem integral_indicator_Ioc (a b : ℝ) : ∫ t, (Ioc a b).indicator (1 : ℝ → ℝ) t = max (b - a) 0 := by
  rw [integral_indicator_one measurableSet_Ioc, Real.volume_real_Ioc]

private theorem integrable_signedStep (s : ℝ) : Integrable (signedStep s) := by
  rw [signedStep_eq_indicator_sub]; exact (integrable_indicator_Ioc _ _).sub (integrable_indicator_Ioc _ _)

private theorem integral_signedStep (s : ℝ) : ∫ a, signedStep s a = s := by
  rw [signedStep_eq_indicator_sub, integral_sub (integrable_indicator_Ioc _ _) (integrable_indicator_Ioc _ _), integral_indicator_Ioc, integral_indicator_Ioc, sub_zero, zero_sub,
    max_zero_sub_max_neg_zero_eq_self]

private theorem integral_abs_signedStep (s : ℝ) : ∫ a, |signedStep s a| = |s| := by
  simp only [abs_signedStep]
  rw [integral_add (integrable_indicator_Ioc _ _) (integrable_indicator_Ioc _ _), integral_indicator_Ioc, integral_indicator_Ioc, sub_zero, zero_sub,
    max_zero_add_max_neg_zero_eq_abs_self]

private theorem integrable_signedStep_mul_snd (x y : LatticeFiltration L) :
    Integrable (fun q : (ℝ × ℝ) × ℝ => signedStep q.1.1 q.2 * q.1.2) ((jointMeasure x y).prod volume) := by
  have hMeasurable : Measurable fun q : (ℝ × ℝ) × ℝ => signedStep q.1.1 q.2 * q.1.2 := by
    refine Measurable.mul (Measurable.sub ?_ ?_) (by fun_prop)
    · exact Measurable.ite (measurableSet_le measurable_snd (by fun_prop)) measurable_const measurable_const
    · exact Measurable.ite (measurableSet_le measurable_snd measurable_const) measurable_const measurable_const
  refine (integrable_prod_iff hMeasurable.aestronglyMeasurable).2 ⟨.of_forall fun p => (integrable_signedStep p.1).mul_const p.2, ?_⟩
  simp only [Real.norm_eq_abs, abs_mul, integral_mul_const, integral_abs_signedStep]
  simpa only [abs_mul] using (integrable_fst_mul_snd x y).abs

private theorem centered_coneInner_step_eq_integral (x y : LatticeFiltration L) (a : ℝ) :
    coneInner (indicatorFiltration (x.step a)) y - (if a ≤ 0 then y.firstMoment else 0) = ∫ p, signedStep p.1 a * p.2 ∂jointMeasure x y := by
  have int : Integrable (fun p : ℝ × ℝ => if a ≤ p.1 then p.2 else 0) (jointMeasure x y) :=
    ((integrable_snd x y).indicator (measurableSet_le (f := fun _ => a) measurable_const measurable_fst)).congr
      (.of_forall fun p => by simp [indicator])
  rw [coneInner_indicator_step, firstMoment_eq_integral_snd x y]
  split_ifs with h
  · rw [← integral_sub int (integrable_snd x y)]
    exact integral_congr_ae (.of_forall fun p => by simp [signedStep, h, sub_mul])
  · rw [sub_zero]
    exact integral_congr_ae (.of_forall fun p => by simp [signedStep, h])

theorem integrable_centered_inner_step (x y : LatticeFiltration L) :
    Integrable fun a => coneInner (indicatorFiltration (x.step a)) y - if a ≤ 0 then y.firstMoment else 0 := by
  simp only [centered_coneInner_step_eq_integral]
  exact (integrable_signedStep_mul_snd x y).integral_prod_right

theorem coneInner_eq_integral_steps (x y : LatticeFiltration L) : coneInner x y = ∫ a, (coneInner (indicatorFiltration (x.step a)) y - if a ≤ 0 then y.firstMoment else 0) := by
  simp only [centered_coneInner_step_eq_integral]
  rw [← integral_integral_swap (integrable_signedStep_mul_snd x y), coneInner_eq_integral]
  simp only [integral_mul_const, integral_signedStep]

theorem integrable_centered_inf_step (S : L) (x : LatticeFiltration L) :
    Integrable fun a => val (S ⊓ x.step a) - if a ≤ 0 then val S else 0 := by
  simpa only [coneInner_indicator_indicator, firstMoment_indicator, inf_comm S] using integrable_centered_inner_step x (indicatorFiltration S)

theorem coneInner_indicator_eq_integral (S : L) (x : LatticeFiltration L) :
    coneInner (indicatorFiltration S) x = ∫ a, (val (S ⊓ x.step a) - if a ≤ 0 then val S else 0) := by
  simpa only [coneInner_indicator_indicator, firstMoment_indicator, inf_comm S, coneInner_comm x] using coneInner_eq_integral_steps x (indicatorFiltration S)

theorem dist_indicator_sq (S T : L) : dist (indicatorFiltration S) (indicatorFiltration T) ^ 2 = ValuedLattice.latticeDistance S T := by
  rw [dist_sq_eq, coneNorm_indicator_sq, coneNorm_indicator_sq, coneInner_indicator_indicator, ValuedLattice.distance_eq_add_sub_twice_inf]

theorem tendsto_val_step_left (x : LatticeFiltration L) (a : ℝ) :
    Tendsto (fun b => val (x.step b)) (𝓝[<] a) (𝓝 (val (x.step a))) := by
  have lim := tendsto_measure_biInter_gt (μ := x.distribution) (a := -a) (s := fun r => Ici (-r))
    (fun _ _ => measurableSet_Ici.nullMeasurableSet) (fun i j _ h => Ici_subset_Ici.2 (neg_le_neg h))
    ⟨-a + 1, by simp, measure_ne_top _ _⟩
  have e : ⋂ r > -a, Ici (-r) = Ici a := by
    ext s
    simp only [mem_iInter, mem_Ici]
    exact ⟨fun h => le_of_forall_lt_imp_le_of_dense fun b hb => by simpa using h (-b) (neg_lt_neg hb),
      fun h r hr => by linarith⟩
  rw [e] at lim
  have neg : Tendsto (fun b : ℝ => -b) (𝓝[<] a) (𝓝[>] (-a)) := tendsto_neg_nhdsLT
  simpa only [← distribution_Ici, Function.comp_def, neg_neg, Measure.real] using
    ((ENNReal.tendsto_toReal (measure_ne_top _ _)).comp lim).comp neg

theorem tendsto_indicator_step_left (x : LatticeFiltration L) (a : ℝ) :
    Tendsto (fun b => indicatorFiltration (x.step b)) (𝓝[<] a) (𝓝 (indicatorFiltration (x.step a))) := by
  have lim : Tendsto (fun b => √(val (x.step b) - val (x.step a))) (𝓝[<] a) (𝓝 0) := by
    simpa using ((tendsto_val_step_left x a).sub_const (val (x.step a))).sqrt
  refine tendsto_iff_dist_tendsto_zero.2 (lim.congr' ?_)
  filter_upwards [self_mem_nhdsWithin] with b hb
  rw [← ValuedLattice.valDist_of_le (x.anti (le_of_lt hb)), ValuedLattice.valDist_comm, ← dist_indicator_sq, Real.sqrt_sq dist_nonneg]

theorem tendsto_coneInner_indicator_step_left (x y : LatticeFiltration L) (a : ℝ) :
    Tendsto (fun b => coneInner (indicatorFiltration (x.step b)) y) (𝓝[<] a) (𝓝 (coneInner (indicatorFiltration (x.step a)) y)) :=
  ((continuous_coneInner.comp (Continuous.prodMk_left y)).tendsto _).comp (tendsto_indicator_step_left x a)

theorem tendsto_val_inf_step_left (S : L) (x : LatticeFiltration L) (a : ℝ) :
    Tendsto (fun b => val (S ⊓ x.step b)) (𝓝[<] a) (𝓝 (val (S ⊓ x.step a))) := by
  simpa only [coneInner_indicator_indicator, inf_comm S] using tendsto_coneInner_indicator_step_left x (indicatorFiltration S) a

theorem le_of_ae_le_of_left_limits {f g : ℝ → ℝ} {a u v : ℝ} (ae : ∀ᵐ b, b < a → f b ≤ g b)
    (hf : Tendsto f (𝓝[<] a) (𝓝 u)) (hg : Tendsto g (𝓝[<] a) (𝓝 v)) : u ≤ v := by
  refine le_of_tendsto_of_tendsto_of_frequently hf hg ((nhdsLT_basis a).frequently_iff.2 fun l hl => ?_)
  obtain ⟨b, hb, mem⟩ := (Measure.dense_of_ae ae).exists_between hl
  exact ⟨b, mem, hb mem.2⟩

theorem eq_of_ae_eq_of_left_limits {f g : ℝ → ℝ} (ae : f =ᵐ[volume] g) {a : ℝ}
    (hf : Tendsto f (𝓝[<] a) (𝓝 (f a))) (hg : Tendsto g (𝓝[<] a) (𝓝 (g a))) : f a = g a :=
  le_antisymm (le_of_ae_le_of_left_limits (ae.mono fun _ h _ => h.le) hf hg) (le_of_ae_le_of_left_limits (ae.mono fun _ h _ => h.ge) hg hf)

theorem ae_eq_of_ae_le_of_integral_ge {f g : ℝ → ℝ} (hf : Integrable f) (hg : Integrable g) (le : ∀ᵐ a, f a ≤ g a)
    (h : ∫ a, g a ≤ ∫ a, f a) : f =ᵐ[volume] g :=
  (integral_eq_iff_of_ae_le hf hg le).1 ((integral_mono_ae hf hg le).antisymm h)

theorem integratedDegree_eq_integral {deg : L → ℝ} {x : LatticeFiltration L}
    (int : Integrable fun a => deg (x.step a) - if a ≤ 0 then deg ⊤ else 0) :
    integratedDegree deg x = ∫ a, (deg (x.step a) - if a ≤ 0 then deg ⊤ else 0) := by
  rw [← integral_add_compl measurableSet_Ioi int, compl_Ioi, integratedDegree]
  congr 1
  · exact setIntegral_congr_fun measurableSet_Ioi fun a ha => by simp [(mem_Ioi.1 ha).not_ge]
  · exact setIntegral_congr_fun measurableSet_Iic fun a ha => by simp [mem_Iic.1 ha]

theorem coneInner_indicator_top (x : LatticeFiltration L) : coneInner (indicatorFiltration ⊤) x = x.firstMoment := by rw [indicator_top, coneInner_const, one_mul]

theorem coneInner_eq_integratedDegree (z x : LatticeFiltration L) : coneInner z x = integratedDegree (fun S => coneInner (indicatorFiltration S) x) z := by
  rw [integratedDegree_eq_integral] <;> simp only [coneInner_indicator_top]
  exacts [coneInner_eq_integral_steps z x, integrable_centered_inner_step z x]

end LinearSystems.LatticeFiltration.IndicatorProof
end

-- Project 11 · P.M81167
section
open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
namespace LinearSystems.LatticeFiltration.IndicatorProof

open MetricCone
variable {L : Type*} [CompleteValuedLattice L]

theorem coneInner_indicator_supermodular (x : LatticeFiltration L) (S T : L) :
    coneInner (indicatorFiltration S) x + coneInner (indicatorFiltration T) x ≤ coneInner (indicatorFiltration (S ⊔ T)) x + coneInner (indicatorFiltration (S ⊓ T)) x := by
  have int := fun U => integrable_centered_inf_step U x
  simp only [coneInner_indicator_eq_integral]
  rw [← integral_add (int _) (int _), ← integral_add (int _) (int _)]
  refine integral_mono ((int _).add (int _)) ((int _).add (int _)) fun a => ?_
  have h₁ := ValuedLattice.val_inf_add_le_val_inf_sup (x.step a) S T
  have h₂ := ValuedLattice.valuation_sup_add_inf S T
  simp only [inf_comm (x.step a)] at h₁
  dsimp only
  split_ifs <;> linarith

theorem dist_indicator (S T : L) : dist (indicatorFiltration S) (indicatorFiltration T) = √(ValuedLattice.latticeDistance S T) := by
  rw [← dist_indicator_sq, Real.sqrt_sq dist_nonneg]

theorem abs_coneInner_indicator_sub_le (S T : L) (x : LatticeFiltration L) :
    |coneInner (indicatorFiltration S) x - coneInner (indicatorFiltration T) x| ≤ coneNorm x * √(ValuedLattice.latticeDistance S T) := by
  rw [coneInner_comm _ x, coneInner_comm _ x, ← dist_indicator]
  exact abs_coneInner_sub_le x _ _

private theorem centered_inf_step_mono (S : L) {x y : LatticeFiltration L} (h : x ≤ y) (a : ℝ) :
    val (S ⊓ x.step a) - (if a ≤ 0 then val S else 0) ≤ val (S ⊓ y.step a) - if a ≤ 0 then val S else 0 :=
  sub_le_sub_right (val_mono (inf_le_inf_left S (h a))) _

theorem coneInner_indicator_mono (S : L) {x y : LatticeFiltration L} (h : x ≤ y) : coneInner (indicatorFiltration S) x ≤ coneInner (indicatorFiltration S) y := by
  rw [coneInner_indicator_eq_integral, coneInner_indicator_eq_integral]
  exact integral_mono (integrable_centered_inf_step S x) (integrable_centered_inf_step S y) (centered_inf_step_mono S h)

theorem eq_of_le_of_firstMoment_ge {x y : LatticeFiltration L} (h : x ≤ y) (hm : y.firstMoment ≤ x.firstMoment) : x = y := by
  rw [← coneInner_indicator_top, ← coneInner_indicator_top, coneInner_indicator_eq_integral, coneInner_indicator_eq_integral] at hm
  have ae := ae_eq_of_ae_le_of_integral_ge (integrable_centered_inf_step ⊤ x) (integrable_centered_inf_step ⊤ y)
    (.of_forall (centered_inf_step_mono ⊤ h)) hm
  refine ext_of_dense (Measure.dense_of_ae ae) fun a ha => ValuedLattice.eq_of_le_of_val_le (h a) ?_
  have : val (⊤ ⊓ x.step a) = val (⊤ ⊓ y.step a) := sub_left_injective ha
  simpa only [top_inf_eq] using this.ge

private theorem step_zero_greatest_maximizer (x : LatticeFiltration L) (S : L) : coneInner (indicatorFiltration S) x ≤ coneInner (indicatorFiltration (x.step 0)) x ∧
    (coneInner (indicatorFiltration (x.step 0)) x ≤ coneInner (indicatorFiltration S) x → S ≤ x.step 0) := by
  have int := fun U => integrable_centered_inf_step U x
  have low : ∀ a ≤ 0, x.step 0 ⊓ x.step a = x.step 0 := fun a ha => inf_eq_left.2 (x.anti ha)
  have le : ∀ a, val (S ⊓ x.step a) - (if a ≤ 0 then val S else 0) ≤
      val (x.step 0 ⊓ x.step a) - if a ≤ 0 then val (x.step 0) else 0 := fun a => by
    split_ifs with ha
    · rw [low a ha, sub_self]
      exact sub_nonpos.2 (val_mono inf_le_left)
    · rw [inf_eq_right.2 (x.anti (not_le.1 ha).le)]
      exact sub_le_sub_right (val_mono inf_le_right) _
  simp only [coneInner_indicator_eq_integral]
  refine ⟨integral_mono (int _) (int _) le, fun h => ?_⟩
  have ae := ae_eq_of_ae_le_of_integral_ge (int _) (int _) (.of_forall le) h
  rw [x.left]
  refine le_iInf₂ fun b hb => ?_
  obtain ⟨c, hc, hbc, hc₀⟩ := (Measure.dense_of_ae ae).exists_between (mem_Iio.1 hb)
  have e : val (S ⊓ x.step c) - val S = 0 := by simpa [hc₀.le, low c hc₀.le] using hc
  exact (ValuedLattice.le_of_rel_nonpos (by rw [ValuedLattice.rel]; linarith)).trans (x.anti hbc.le)

-- Translate level a to 0 to apply the preceding extremal property.
theorem step_greatest_maximizer (x : LatticeFiltration L) (a : ℝ) (S : L) :
    coneInner (indicatorFiltration S) x - a * val S ≤ coneInner (indicatorFiltration (x.step a)) x - a * val (x.step a) ∧
    (coneInner (indicatorFiltration (x.step a)) x - a * val (x.step a) ≤ coneInner (indicatorFiltration S) x - a * val S → S ≤ x.step a) := by
  simpa only [coneInner_translate_right, firstMoment_indicator, step_translate, zero_sub, neg_neg, neg_mul, ← sub_eq_add_neg] using
    step_zero_greatest_maximizer (x.translate (-a)) S

theorem integral_excess_le_box {x y : LatticeFiltration L} (h : ∀ a, 0 ≤ coneInner (indicatorFiltration (x.step a)) y) (c : ℝ) :
    ∫ a, max (a - c) 0 ∂x.distribution ≤ ∫ a, max (a - c) 0 ∂(x ⊞₂ y).distribution := by
  have integrableExcess : Integrable (fun p : ℝ × ℝ => max (p.1 - c) 0) (jointMeasure x y) :=
    ((integrable_fst x y).sub (integrable_const c)).pos_part
  have integrableCorrection : Integrable (fun p : ℝ × ℝ => if c ≤ p.1 then p.2 else 0) (jointMeasure x y) :=
    ((integrable_snd x y).indicator (measurableSet_le (f := fun _ => c) measurable_const measurable_fst)).congr
      (.of_forall fun p => by simp [indicator])
  have integrableBoxExcess : Integrable (fun p : ℝ × ℝ => max (p.1 + p.2 - c) 0) (jointMeasure x y) :=
    (((integrable_fst x y).add (integrable_snd x y)).sub (integrable_const c)).pos_part
  rw [distribution_box, ← map_fst_jointMeasure x y, integral_map (by fun_prop) (by fun_prop), integral_map (by fun_prop) (by fun_prop)]
  refine (le_add_of_nonneg_right (h c)).trans ?_
  rw [coneInner_indicator_step, ← integral_add integrableExcess integrableCorrection]
  refine integral_mono (integrableExcess.add integrableCorrection) integrableBoxExcess fun p => ?_
  dsimp only
  split_ifs with hp
  · rw [max_eq_left (sub_nonneg.2 hp)]
    exact le_max_of_le_left (by linarith)
  · rw [max_eq_right (sub_nonpos.2 (not_le.1 hp).le), add_zero]
    exact le_max_right _ _

end LinearSystems.LatticeFiltration.IndicatorProof
end

end RationalAbcReading.LocalGeometry
end
