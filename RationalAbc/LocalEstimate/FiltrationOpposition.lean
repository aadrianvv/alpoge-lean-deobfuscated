import RationalAbc.LocalEstimate.FiltrationIndicators
import RationalAbc.Lifts.OppositePoints
/-!
# Opposite filtrations and cancellation

P.M83562 identifies an opposite pair x, x' by the equation s + t = 0
almost everywhere in the joint measure. The meet of steps at a and −b
then has value equal to the mass of [a,b]. At a non-atom a the steps
at a and −a therefore meet in bottom. Their values sum to the total
value, giving complementarity. At any level a, the join of steps of
x' strictly above −a also gives a complement of the step of x at a.

P.M20991 studies order-preserving maps that preserve value and top.
They preserve the cone norm and can only increase the pairing. If the
reverse inequality holds, the entire joint measure is preserved.
Preservation of meets gives a separate description of the image. The
last estimate treats a different hypothesis, a bound on differences
of values with preservation of top and bottom.

P.M66584 turns cancellation against an indicator into a splitting
condition at all levels with no atom. For a test filtration, cancellation
on every step is equivalent to a single vanishing sum of pairings.
P.M39259 computes the first moment after restriction to [b,a] by
subtracting the pairing at the lower endpoint from the one at the upper.
-/

noncomputable section
namespace RationalAbcReading.LocalGeometry
open RationalAbcReading.Lifts

-- Project 11 · P.M83562
section
open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
namespace LinearSystems.LatticeFiltration.IndicatorProof

open MetricCone
variable {L : Type*} [CompleteValuedLattice L]

variable {x x' : LatticeFiltration L}

theorem opposite_iff_ae_sum_zero : IsOpposite x x' ↔ ∀ᵐ p ∂jointMeasure x x', p.1 + p.2 = 0 := by
  constructor
  · intro h
    have zero : ∀ᵐ a ∂(0 : LatticeFiltration L).distribution, a ∈ Icc (-0 : ℝ) 0 :=
      ae_mem_Icc_of_steps (step_const_of_le (by simp)) fun a ha => step_const_of_lt ha
    rw [← h, distribution_box] at zero
    filter_upwards [ae_of_ae_map (by fun_prop) zero] with p hp using by simpa using hp
  · intro h
    refine coneNorm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 ?_)
    rw [coneNorm_sq_eq_integral, distribution_box, integral_map (by fun_prop) (by fun_prop)]
    exact integral_eq_zero_of_ae (h.mono fun p hp => by simp [hp])

theorem jointMeasure_of_opposite (h : IsOpposite x x') : jointMeasure x x' = x.distribution.map fun a => (a, -a) := by
  rw [← map_fst_jointMeasure x x', Measure.map_map (by fun_prop) measurable_fst]
  refine Measure.map_id.symm.trans (Measure.map_congr ?_)
  filter_upwards [opposite_iff_ae_sum_zero.1 h] with p hp using Prod.ext rfl (eq_neg_of_add_eq_zero_right hp)

theorem distribution_of_opposite (h : IsOpposite x x') : x'.distribution = x.distribution.map Neg.neg := by
  rw [← map_snd_jointMeasure x x', jointMeasure_of_opposite h, Measure.map_map measurable_snd (by fun_prop)]
  rfl

theorem firstMoment_of_opposite (h : IsOpposite x x') : x'.firstMoment = -x.firstMoment := by
  rw [firstMoment, distribution_of_opposite h, integral_map (by fun_prop) (by fun_prop), integral_neg, firstMoment]

theorem val_inf_opposite_steps (h : IsOpposite x x') (a b : ℝ) : val (x.step a ⊓ x'.step (-b)) = x.distribution.real (Icc a b) := by
  rw [← jointMeasure_Ici_prod_Ici, jointMeasure_of_opposite h, map_measureReal_apply (by fun_prop) (measurableSet_Ici.prod measurableSet_Ici)]
  congr 1
  ext s
  simp [Prod.le_def]

theorem totalValue_le_opposite_steps (h : IsOpposite x x') (a : ℝ) : totalValue L ≤ val (x.step a) + val (x'.step (-a)) := by
  have e : val (x'.step (-a)) = x.distribution.real (Iic a) := by
    rw [← distribution_Ici, distribution_of_opposite h, map_measureReal_apply (by fun_prop) measurableSet_Ici]
    congr 1
    ext s
    simp
  have := measureReal_mono (μ := x.distribution) (Iio_subset_Iic_self (a := a))
  rw [distribution_Iio] at this
  linarith

theorem inf_opposite_steps_eq_bot_of_null (h : IsOpposite x x') {a b : ℝ} (hab : x.distribution (Icc a b) = 0) : x.step a ⊓ x'.step (-b) = ⊥ :=
  CompleteValuedLattice.eq_bot_of_val_nonpos (by rw [val_inf_opposite_steps h, Measure.real, hab, ENNReal.toReal_zero])

private theorem val_sup_of_inf_eq_bot {S T : L} (h : S ⊓ T = ⊥) : val (S ⊔ T) = val S + val T := by
  rw [← ValuedLattice.valuation_sup_add_inf, h, CompleteValuedLattice.val_bot, add_zero]

-- The interval [a,a] is null, so the meet is bottom. The sum of values gives top.
theorem isCompl_of_opposite_of_no_atom (h : IsOpposite x x') {a : ℝ} (ha : x.distribution {a} = 0) : IsCompl (x.step a) (x'.step (-a)) := by
  have hInfBot := inf_opposite_steps_eq_bot_of_null h (a := a) (b := a) (by rwa [Icc_self])
  exact .of_eq hInfBot (CompleteValuedLattice.eq_top_of_total_le (by rw [val_sup_of_inf_eq_bot hInfBot]; exact totalValue_le_opposite_steps h a))

theorem isCompl_iSup_of_opposite (h : IsOpposite x x') (a : ℝ) : IsCompl (x.step a) (⨆ b ∈ Ioi (-a), x'.step b) := by
  have hInfBot : ∀ c < a, x.step a ⊓ x'.step (-c) = ⊥ := fun c hc =>
    inf_opposite_steps_eq_bot_of_null h (by rw [Icc_eq_empty hc.not_ge, measure_empty])
  refine .of_eq ?_ (CompleteValuedLattice.eq_top_of_total_le ?_)
  · have : Nonempty (Ioi (-a)) := ⟨⟨-a + 1, by simp⟩⟩
    have dir : Directed (· ≤ ·) fun b : Ioi (-a) => x'.step b :=
      (x'.anti.comp_monotone (Subtype.mono_coe _)).directed_le
    rw [iSup_subtype', CompleteValuedLattice.inf_iSup_directed dir]
    exact iSup_eq_bot.2 fun b => by simpa using hInfBot (-b) (neg_lt.1 b.2)
  · rw [← add_le_add_iff_right (val (x.step a))]
    refine le_of_ae_le_of_left_limits (f := fun _ => totalValue L + val (x.step a)) (.of_forall fun c hc => ?_) tendsto_const_nhds
      ((tendsto_val_step_left x a).const_add _)
    have h₁ := val_sup_of_inf_eq_bot (hInfBot c hc)
    have h₂ := val_mono (sup_le_sup_left
      (le_iSup₂ (f := fun b (_ : b ∈ Ioi (-a)) => x'.step b) (-c) (neg_lt_neg hc)) (x.step a))
    linarith [totalValue_le_opposite_steps h c]

private theorem ae_partition_of_isCompl {a b : ℝ} (h : IsCompl (x.step a) (x'.step b)) :
    ∀ᵐ p ∂jointMeasure x x', ¬(a ≤ p.1 ∧ b ≤ p.2) ∧ (a ≤ p.1 ∨ b ≤ p.2) := by
  have meet : (jointMeasure x x').real (Ici a ×ˢ Ici b) = 0 := by rw [jointMeasure_Ici_prod_Ici, h.inf_eq_bot, CompleteValuedLattice.val_bot]
  have m₁ : MeasurableSet (Ici a ×ˢ (univ : Set ℝ)) := measurableSet_Ici.prod .univ
  have m₂ : MeasurableSet ((univ : Set ℝ) ×ˢ Ici b) := .prod .univ measurableSet_Ici
  have join : (jointMeasure x x').real (Ici a ×ˢ univ ∪ univ ×ˢ Ici b)ᶜ = 0 := by
    have e := measureReal_union_add_inter (μ := jointMeasure x x') (s := Ici a ×ˢ univ) m₂
    rw [prod_inter_prod, inter_univ, univ_inter, meet, jointMeasure_Ici_prod_univ, jointMeasure_univ_prod_Ici,
      ← val_sup_of_inf_eq_bot h.inf_eq_bot, h.sup_eq_top, add_zero] at e
    rw [measureReal_compl (m₁.union m₂), e, jointMeasure_univ, totalValue, sub_self]
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 ((measureReal_eq_zero_iff).1 meet),
    measure_eq_zero_iff_ae_notMem.1 ((measureReal_eq_zero_iff).1 join)] with p h₁ h₂
  exact ⟨h₁, (not_not.1 h₂).imp And.left And.right⟩

theorem opposite_of_dense_isCompl {D : Set ℝ} (hD : Dense D) (h : ∀ a ∈ D, IsCompl (x.step a) (x'.step (-a))) : IsOpposite x x' := by
  obtain ⟨E, sub, count, hE⟩ := hD.exists_countable_dense_subset
  refine opposite_iff_ae_sum_zero.2 ?_
  filter_upwards [(ae_ball_iff count).2 fun a ha => ae_partition_of_isCompl (h a (sub ha))] with p hp
  rcases lt_trichotomy (-p.2) p.1 with hlt | heq | hlt
  · obtain ⟨a, ha, h₁, h₂⟩ := hE.exists_between hlt
    exact absurd ⟨h₂.le, by linarith⟩ (hp a ha).1
  · linarith
  · obtain ⟨a, ha, h₁, h₂⟩ := hE.exists_between hlt
    rcases (hp a ha).2 with h₃ | h₃ <;> linarith

theorem opposite_comp (h : IsOpposite x x') (φ : ℝ → ℝ) (hφ : MonotoneLinearGrowth φ) (hφ' : MonotoneLinearGrowth fun a => -φ (-a)) :
    IsOpposite (comp φ hφ x) (comp _ hφ' x') := by
  have hMeasurable : Measurable fun p : ℝ × ℝ => (φ p.1, -φ (-p.2)) :=
    (hφ.mono.measurable.comp measurable_fst).prodMk (hφ'.mono.measurable.comp measurable_snd)
  rw [opposite_iff_ae_sum_zero, jointMeasure_comp, ae_map_iff hMeasurable.aemeasurable (measurableSet_eq_fun (by fun_prop) measurable_const)]
  filter_upwards [opposite_iff_ae_sum_zero.1 h] with p hp
  rw [neg_eq_of_add_eq_zero_left hp, add_neg_cancel]

theorem ae_no_atom (x : LatticeFiltration L) : ∀ᵐ a, x.distribution {a} = 0 := by
  have count : {a | 0 < x.distribution {a}}.Countable :=
    Measure.countable_meas_pos_of_disjoint_iUnion (fun a => measurableSet_singleton a)
      fun _ _ h => disjoint_singleton.2 h
  filter_upwards [count.ae_notMem volume] with a ha using nonpos_iff_eq_zero.1 (not_lt.1 ha)

end LinearSystems.LatticeFiltration.IndicatorProof
end

-- Project 11 · P.M20991
section
open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
namespace LinearSystems.LatticeFiltration.IndicatorProof

open MetricCone
variable {L : Type*} [CompleteValuedLattice L]

section ValuePreserving
variable {L' : Type*} [CompleteValuedLattice L'] (f : L →o L') (hVal : ∀ a, val (f a) = val a) (ht : f ⊤ = ⊤)

include hVal in
private theorem val_inf_le_map (S T : L) : val (S ⊓ T) ≤ val (f S ⊓ f T) :=
  (hVal _).ge.trans (val_mono (f.mono.map_inf_le S T))

include hVal in
private theorem centered_inf_step_le_map (S : L) (y : LatticeFiltration L) (b : ℝ) : val (S ⊓ y.step b) - (if b ≤ 0 then val S else 0) ≤
    val (f S ⊓ f (y.step b)) - if b ≤ 0 then val (f S) else 0 := by
  rw [hVal S]
  exact sub_le_sub_right (val_inf_le_map f hVal _ _) _

private theorem coneInner_indicator_le_map (S : L) (y : LatticeFiltration L) : coneInner (indicatorFiltration S) y ≤ coneInner (indicatorFiltration (f S)) (mapPreserving f hVal ht y) := by
  rw [coneInner_indicator_eq_integral, coneInner_indicator_eq_integral]
  exact integral_mono (integrable_centered_inf_step _ _) (integrable_centered_inf_step _ _) (centered_inf_step_le_map f hVal S y)

private theorem centered_inner_step_le_map (x y : LatticeFiltration L) (a : ℝ) : coneInner (indicatorFiltration (x.step a)) y - (if a ≤ 0 then y.firstMoment else 0) ≤
    coneInner (indicatorFiltration (f (x.step a))) (mapPreserving f hVal ht y) - if a ≤ 0 then (mapPreserving f hVal ht y).firstMoment else 0 := by
  rw [firstMoment_mapPreserving]
  exact sub_le_sub_right (coneInner_indicator_le_map f hVal ht _ y) _

theorem coneInner_le_and_coneNorm_eq_map (x y : LatticeFiltration L) :
    coneInner x y ≤ coneInner (mapPreserving f hVal ht x) (mapPreserving f hVal ht y) ∧ coneNorm (mapPreserving f hVal ht x) = coneNorm x := by
  refine ⟨?_, (sq_eq_sq₀ (coneNorm_nonneg _) (coneNorm_nonneg _)).1 (by rw [coneNorm_sq_eq_integral, coneNorm_sq_eq_integral, distribution_mapPreserving])⟩
  rw [coneInner_eq_integral_steps, coneInner_eq_integral_steps]
  exact integral_mono (integrable_centered_inner_step _ _) (integrable_centered_inner_step _ _) (centered_inner_step_le_map f hVal ht x y)

private theorem val_inf_step_eq_of_reverse {S : L} {y : LatticeFiltration L} (h : coneInner (indicatorFiltration (f S)) (mapPreserving f hVal ht y) ≤ coneInner (indicatorFiltration S) y) (b : ℝ) :
    val (S ⊓ y.step b) = val (f S ⊓ f (y.step b)) := by
  rw [coneInner_indicator_eq_integral, coneInner_indicator_eq_integral] at h
  have ae := ae_eq_of_ae_le_of_integral_ge (integrable_centered_inf_step S y) (integrable_centered_inf_step (f S) (mapPreserving f hVal ht y))
    (.of_forall (centered_inf_step_le_map f hVal S y)) h
  refine eq_of_ae_eq_of_left_limits (ae.mono fun c hc => ?_) (tendsto_val_inf_step_left S y b)
    (tendsto_val_inf_step_left (f S) (mapPreserving f hVal ht y) b)
  simpa only [hVal S, sub_left_inj] using hc

theorem jointMeasure_map_of_coneInner_le {x y : LatticeFiltration L} (h : coneInner (mapPreserving f hVal ht x) (mapPreserving f hVal ht y) ≤ coneInner x y) :
    jointMeasure (mapPreserving f hVal ht x) (mapPreserving f hVal ht y) = jointMeasure x y := by
  rw [coneInner_eq_integral_steps, coneInner_eq_integral_steps] at h
  have ae := ae_eq_of_ae_le_of_integral_ge (integrable_centered_inner_step x y) (integrable_centered_inner_step (mapPreserving f hVal ht x) (mapPreserving f hVal ht y))
    (.of_forall (centered_inner_step_le_map f hVal ht x y)) h
  refine jointMeasure_unique _ _ fun a b => ?_
  rw [jointMeasure_Ici_prod_Ici]
  refine val_inf_step_eq_of_reverse f hVal ht (eq_of_ae_eq_of_left_limits (ae.mono fun c hc => ?_) (tendsto_coneInner_indicator_step_left x y a)
    (tendsto_coneInner_indicator_step_left (mapPreserving f hVal ht x) (mapPreserving f hVal ht y) a)).ge b
  simpa only [firstMoment_mapPreserving, sub_left_inj] using hc

variable (hi : ∀ a b, f (a ⊓ b) = f a ⊓ f b)
include hVal hi in
private theorem reflects_order {a b : L} (h : f a ≤ f b) : a ≤ b :=
  ValuedLattice.le_of_rel_nonpos (by rw [ValuedLattice.rel, ← hVal, ← hVal (a ⊓ b), hi, inf_eq_left.2 h, sub_self])

include hi in

theorem range_mapPreserving : range (mapPreserving f hVal ht) = {y | ∀ a, y.step a ∈ range f} := by
  refine Subset.antisymm (by rintro _ ⟨x, rfl⟩ a; exact ⟨_, rfl⟩) fun y hy => ?_
  choose s hs using hy
  have inj : Function.Injective f := fun a b e => (reflects_order f hVal hi e.le).antisymm (reflects_order f hVal hi e.ge)
  have anti : Antitone s := fun a b hab => reflects_order f hVal hi (by rw [hs, hs]; exact y.anti hab)
  have hValueDifference : ∀ A B : L, B ≤ A → val (f A) - val (f B) ≤ 1 * (val A - val B) :=
    fun A B _ => by rw [hVal, hVal, one_mul]
  have hStepValue : ∀ a, val (s a) = val (y.step a) := fun a => by rw [← hs, hVal]
  have hTotalValue : totalValue L = totalValue L' := by rw [totalValue, totalValue, ← hVal, ht]
  refine ⟨⟨s, anti, fun a => inj ?_, inj ?_, inj ?_, ?_, ?_⟩, LatticeFiltration.ext (funext hs)⟩
  · have : Nonempty (Iio a) := ⟨⟨a - 1, by simp⟩⟩
    have dir : Directed (· ≥ ·) fun b : Iio a => s b := (anti.comp_monotone (Subtype.mono_coe _)).directed_ge
    rw [hs, y.left, iInf_subtype', iInf_subtype', CompleteValuedLattice.map_iInf_directed f.mono hValueDifference dir]
    simp only [hs]
  · rw [CompleteValuedLattice.map_iSup_directed f.mono hValueDifference anti.directed_le, ht]
    simpa only [hs] using y.top
  · rw [CompleteValuedLattice.map_iInf_directed f.mono hValueDifference anti.directed_ge, map_bot_of_val_eq f hVal]
    simpa only [hs] using y.bot
  · simpa only [hStepValue] using y.integrablePositive
  · simpa only [hStepValue, hTotalValue] using y.integrableNegative
end ValuePreserving

section ValueBounded
variable {L' : Type*} [CompleteValuedLattice L'] (f : L →o L') (C : ℝ)
  (hValBound : ∀ a b, b ≤ a → val (f a) - val (f b) ≤ C * (val a - val b)) (ht : f ⊤ = ⊤) (hb : f ⊥ = ⊥)

private theorem shiftedRelativeIntegral_mapBounded_le (x y : LatticeFiltration L) {r : ℝ} (hr : 0 ≤ r) :
    shiftedRelativeIntegral (mapBounded f C hValBound ht hb x) (mapBounded f C hValBound ht hb y) r ≤ C * shiftedRelativeIntegral x y r := by
  rw [shiftedRelativeIntegral, shiftedRelativeIntegral, ← integral_const_mul]
  refine integral_mono (integrable_rel _ _ r hr) ((integrable_rel x y r hr).const_mul C) fun a => ?_
  exact (sub_le_sub_left (val_mono (f.mono.map_inf_le _ _)) _).trans (hValBound _ _ inf_le_left)

theorem dist_mapBounded_le (x y : LatticeFiltration L) : dist (mapBounded f C hValBound ht hb x) (mapBounded f C hValBound ht hb y) ≤ √C * dist x y := by
  have pos : 0 ≤ 2 * ∫ r in Ioi (0 : ℝ), (shiftedRelativeIntegral x y r + shiftedRelativeIntegral y x r) :=
    mul_nonneg zero_le_two (integral_nonneg fun r => add_nonneg
      (integral_nonneg fun _ => ValuedLattice.rel_nonneg _ _) (integral_nonneg fun _ => ValuedLattice.rel_nonneg _ _))
  rw [dist_eq_sqrt_integral, dist_eq_sqrt_integral, ← Real.sqrt_mul' _ pos, mul_left_comm, ← integral_const_mul C]
  refine Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left ?_ zero_le_two)
  refine setIntegral_mono_on ((integrableOn_shiftedRelativeIntegral _ _).add (integrableOn_shiftedRelativeIntegral _ _))
    (((integrableOn_shiftedRelativeIntegral x y).add (integrableOn_shiftedRelativeIntegral y x)).const_mul C) measurableSet_Ioi fun r hr => ?_
  rw [mul_add]
  exact add_le_add (shiftedRelativeIntegral_mapBounded_le f C hValBound ht hb x y (le_of_lt hr)) (shiftedRelativeIntegral_mapBounded_le f C hValBound ht hb y x (le_of_lt hr))

end ValueBounded

end LinearSystems.LatticeFiltration.IndicatorProof
end

-- Project 11 · P.M66584
section
open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
namespace LinearSystems.LatticeFiltration.IndicatorProof

open MetricCone
variable {L : Type*} [CompleteValuedLattice L]

variable {x x' : LatticeFiltration L}

theorem cancelsOnSteps_iff (h : IsOpposite x x') (z : LatticeFiltration L) : CancelsOnSteps x x' z ↔ coneInner z x + coneInner z x' = 0 := by
  have split : ∀ a, (coneInner (indicatorFiltration (z.step a)) x - if a ≤ 0 then x.firstMoment else 0) +
      (coneInner (indicatorFiltration (z.step a)) x' - if a ≤ 0 then x'.firstMoment else 0) =
      coneInner (indicatorFiltration (z.step a)) x + coneInner (indicatorFiltration (z.step a)) x' := fun a => by
    rw [firstMoment_of_opposite h]
    split_ifs <;> ring
  have int : Integrable fun a => coneInner (indicatorFiltration (z.step a)) x + coneInner (indicatorFiltration (z.step a)) x' :=
    ((integrable_centered_inner_step z x).add (integrable_centered_inner_step z x')).congr (.of_forall split)
  have hIntegral : coneInner z x + coneInner z x' = ∫ a, (coneInner (indicatorFiltration (z.step a)) x + coneInner (indicatorFiltration (z.step a)) x') := by
    rw [coneInner_eq_integral_steps z x, coneInner_eq_integral_steps z x', ← integral_add (integrable_centered_inner_step z x) (integrable_centered_inner_step z x')]
    simp only [split]
  rw [hIntegral]
  refine ⟨fun k => integral_eq_zero_of_ae (.of_forall k), fun e a => ?_⟩
  have ae := ae_eq_of_ae_le_of_integral_ge int (integrable_zero ..) (.of_forall fun a => opposite_sum_le h _) (by simp [e])
  exact eq_of_ae_eq_of_left_limits ae ((tendsto_coneInner_indicator_step_left z x a).add (tendsto_coneInner_indicator_step_left z x' a))
    tendsto_const_nhds

private theorem coneInner_sum_eq_integral_defect (x x' : LatticeFiltration L) (S : L) :
    Integrable (fun a => val (S ⊓ x.step a) + val (S ⊓ x'.step (-a)) - val S) ∧
    coneInner (indicatorFiltration S) x + coneInner (indicatorFiltration S) x' = ∫ a, (val (S ⊓ x.step a) + val (S ⊓ x'.step (-a)) - val S) := by
  have int := integrable_centered_inf_step S x
  have hReflectedIntegrable := (integrable_centered_inf_step S x').comp_neg
  have ae : (fun a => (val (S ⊓ x.step a) - if a ≤ 0 then val S else 0) +
      (val (S ⊓ x'.step (-a)) - if -a ≤ 0 then val S else 0)) =ᵐ[volume]
      fun a => val (S ⊓ x.step a) + val (S ⊓ x'.step (-a)) - val S := by
    filter_upwards [compl_mem_ae_iff.2 (measure_singleton (0 : ℝ))] with a ha
    rcases lt_or_gt_of_ne (show a ≠ 0 from ha) with h | h
    · rw [ite_eq_left h.le, ite_eq_right (by linarith)]
      ring
    · rw [ite_eq_right h.not_ge, ite_eq_left (by linarith)]
      ring
  refine ⟨(int.add hReflectedIntegrable).congr ae, ?_⟩
  rw [← integral_congr_ae ae, integral_add int hReflectedIntegrable, coneInner_indicator_eq_integral, coneInner_indicator_eq_integral,
    integral_neg_eq_self fun a => val (S ⊓ x'.step a) - if a ≤ 0 then val S else 0]

private theorem val_sup_of_opposite_of_no_atom (h : IsOpposite x x') (S : L) {a : ℝ} (ha : x.distribution {a} = 0) :
    val (S ⊓ x.step a ⊔ S ⊓ x'.step (-a)) = val (S ⊓ x.step a) + val (S ⊓ x'.step (-a)) := by
  rw [← ValuedLattice.valuation_sup_add_inf, ← inf_inf_distrib_left, (isCompl_of_opposite_of_no_atom h ha).inf_eq_bot, inf_bot_eq, CompleteValuedLattice.val_bot, add_zero]

theorem cancelsOnIndicator_iff_val_le (h : IsOpposite x x') (S : L) :
    CancelsOnIndicator x x' S ↔ ∀ a, val S ≤ val (S ⊓ x.step a) + val (S ⊓ x'.step (-a)) := by
  obtain ⟨int, eq⟩ := coneInner_sum_eq_integral_defect x x' S
  refine ⟨fun k a => ?_, fun k => (opposite_sum_le h _).antisymm (eq ▸ integral_nonneg fun a => sub_nonneg.2 (k a))⟩
  have le : ∀ᵐ b, val (S ⊓ x.step b) + val (S ⊓ x'.step (-b)) - val S ≤ (0 : ℝ → ℝ) b := by
    filter_upwards [ae_no_atom x] with b hb
    rw [← val_sup_of_opposite_of_no_atom h S hb]
    exact sub_nonpos.2 (val_mono (sup_le inf_le_left inf_le_left))
  have ae := ae_eq_of_ae_le_of_integral_ge int (integrable_zero ..) le (by rw [← eq, k]; simp)
  refine le_of_ae_le_of_left_limits ?_ tendsto_const_nhds ((tendsto_val_inf_step_left S x a).add_const _)
  filter_upwards [ae] with b hb hba
  have := val_mono (inf_le_inf_left S (x'.anti (neg_le_neg hba.le)))
  rw [Pi.zero_apply] at hb
  linarith

-- At a non-atom the two pieces are disjoint, so their values add.
theorem cancelsOnIndicator_iff_split (h : IsOpposite x x') (S : L) : CancelsOnIndicator x x' S ↔
    ∀ a, x.distribution {a} = 0 → S = (S ⊓ x.step a) ⊔ (S ⊓ x'.step (-a)) := by
  refine ⟨fun k a ha => ?_, fun k => (opposite_sum_le h _).antisymm ?_⟩
  · refine (ValuedLattice.eq_of_le_of_val_le (sup_le inf_le_left inf_le_left) ?_).symm
    rw [val_sup_of_opposite_of_no_atom h S ha]
    exact (cancelsOnIndicator_iff_val_le h S).1 k a
  · rw [(coneInner_sum_eq_integral_defect x x' S).2]
    refine integral_nonneg_of_ae ?_
    filter_upwards [ae_no_atom x] with a ha
    rw [← val_sup_of_opposite_of_no_atom h S ha, ← k a ha, sub_self]
    rfl

theorem cancelsOnIndicator_sup_inf (h : IsOpposite x x') {S T : L} (hS : CancelsOnIndicator x x' S) (hT : CancelsOnIndicator x x' T) :
    CancelsOnIndicator x x' (S ⊔ T) ∧ CancelsOnIndicator x x' (S ⊓ T) := by
  have h₁ := coneInner_indicator_supermodular x S T
  have h₂ := coneInner_indicator_supermodular x' S T
  have h₃ := opposite_sum_le h (indicatorFiltration (S ⊔ T))
  have h₄ := opposite_sum_le h (indicatorFiltration (S ⊓ T))
  simp only [CancelsOnIndicator] at *
  constructor <;> linarith

theorem cancelsOnIndicator_closed (h : IsOpposite x x') : CancelsOnIndicator x x' ⊥ ∧ CancelsOnIndicator x x' ⊤ ∧
    SupClosed {S | CancelsOnIndicator x x' S} ∧ InfClosed {S | CancelsOnIndicator x x' S} ∧
    ValuedLattice.valClosure {S | CancelsOnIndicator x x' S} ⊆ {S | CancelsOnIndicator x x' S} := by
  refine ⟨by simp [CancelsOnIndicator, indicator_bot], by simp [CancelsOnIndicator, coneInner_indicator_top, firstMoment_of_opposite h],
    fun _ hS _ hT => (cancelsOnIndicator_sup_inf h hS hT).1, fun _ hS _ hT => (cancelsOnIndicator_sup_inf h hS hT).2, fun S hS => ?_⟩
  refine (isClosed_orthogonal x x').closure_subset (a := indicatorFiltration S) (Metric.mem_closure_iff.2 fun ε hε => ?_)
  obtain ⟨T, hT, d⟩ := hS (ε ^ 2) (by positivity)
  exact ⟨indicatorFiltration T, hT, by rwa [dist_indicator, Real.sqrt_lt' hε]⟩

private theorem val_le_of_cancellation_and_step_bounds (h : IsOpposite x x') {S A B : L} (hS : CancelsOnIndicator x x' S) {t : ℝ} (hA : x.step t ≤ A)
    (hB : ∀ c < t, x'.step (-c) ≤ B) : val S ≤ val (S ⊓ A) + val (S ⊓ B) := by
  refine le_trans ?_ (add_le_add_left (val_mono (inf_le_inf_left S hA)) _)
  refine le_of_ae_le_of_left_limits (.of_forall fun c hc => ?_) tendsto_const_nhds
    ((tendsto_val_inf_step_left S x t).add_const _)
  exact ((cancelsOnIndicator_iff_val_le h S).1 hS c).trans (add_le_add_right (val_mono (inf_le_inf_left S (hB c hc))) _)

theorem cancelsOnIndicator_comp (h : IsOpposite x x') (φ : ℝ → ℝ) (hφ : MonotoneLinearGrowth φ) (hφ' : MonotoneLinearGrowth fun a => -φ (-a))
    {S : L} (hS : CancelsOnIndicator x x' S) : CancelsOnIndicator (LatticeFiltration.comp φ hφ x) (LatticeFiltration.comp _ hφ' x') S := by
  refine (cancelsOnIndicator_iff_val_le (opposite_comp h φ hφ hφ') S).2 fun a => ?_
  have up : ∀ b, a ≤ φ b → x.step b ≤ (LatticeFiltration.comp φ hφ x).step a := fun b hb =>
    le_iSup₂ (f := fun b (_ : b ∈ {b | a ≤ φ b}) => x.step b) b hb
  have down : ∀ c, φ c ≤ a → x'.step (-c) ≤ (LatticeFiltration.comp _ hφ' x').step (-a) := fun c hc =>
    le_iSup₂ (f := fun b (_ : b ∈ {b | -a ≤ -φ (-b)}) => x'.step b) (-c) (by simpa using hc)
  by_cases all : ∀ b, a ≤ φ b
  · rw [top_le_iff.1 (x.top.ge.trans (iSup_le fun b => up b (all b))), inf_top_eq]
    exact le_add_of_nonneg_right (val_nonneg _)
  by_cases all' : ∀ c, φ c ≤ a
  · have top : ⊤ ≤ (LatticeFiltration.comp _ hφ' x').step (-a) :=
      x'.top.ge.trans (iSup_le fun b => by simpa using down (-b) (all' _))
    rw [top_le_iff.1 top, inf_top_eq]
    exact le_add_of_nonneg_left (val_nonneg _)
  push Not at all all'
  obtain ⟨c₀, hc₀⟩ := all
  obtain ⟨b₀, hb₀⟩ := all'
  have bdd : BddBelow {b | a ≤ φ b} := ⟨c₀, fun b hb => (hφ.mono.reflect_lt (hc₀.trans_le hb)).le⟩
  have below : ∀ c < sInf {b | a ≤ φ b}, φ c ≤ a := fun c hc =>
    (not_le.1 fun hac => hc.not_ge (csInf_le bdd hac)).le
  have above : ∀ b, sInf {b | a ≤ φ b} < b → a ≤ φ b := fun b hb => by
    obtain ⟨b', hb', lt⟩ := exists_lt_of_csInf_lt ⟨b₀, hb₀.le⟩ hb
    exact hb'.trans (hφ.mono lt.le)
  rcases le_total a (φ (sInf {b | a ≤ φ b})) with ht | ht
  · exact val_le_of_cancellation_and_step_bounds h hS (up _ ht) fun c hc => down c (below c hc)
  · rw [add_comm]
    exact val_le_of_cancellation_and_step_bounds ((box_comm _ _).trans h) ((add_comm _ _).trans hS) (down _ ht)
      fun c hc => up _ (above _ (lt_neg.1 hc))

end LinearSystems.LatticeFiltration.IndicatorProof
end

-- Project 11 · P.M39259
section
open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
namespace LinearSystems.LatticeFiltration.IndicatorProof

open MetricCone
variable {L : Type*} [CompleteValuedLattice L]

section Icc
variable {b a : L} [hba : Fact (b ≤ a)]

theorem val_inf_intervalProjection (T : Icc b a) (U : L) : val (T ⊓ intervalProjection b a U) = val (T.1 ⊓ U) - val (b ⊓ U) := by
  have h₁ : T.1 ⊓ (U ⊓ a ⊔ b) = b ⊔ T.1 ⊓ U := by
    rw [inf_comm, sup_comm, sup_inf_assoc_of_le _ T.2.1, inf_assoc, inf_eq_right.2 T.2.2, inf_comm]
  have h₂ := ValuedLattice.valuation_sup_add_inf b (T.1 ⊓ U)
  rw [← inf_assoc, inf_eq_left.2 T.2.1] at h₂
  change val (T.1 ⊓ (U ⊓ a ⊔ b)) - val b = _
  rw [h₁]
  linarith

theorem coneInner_indicator_restrictInterval (T : Icc b a) (x : LatticeFiltration L) : coneInner (indicatorFiltration T) (restrictInterval b a x) = coneInner (indicatorFiltration T.1) x - coneInner (indicatorFiltration b) x := by
  simp only [coneInner_indicator_eq_integral]
  rw [← integral_sub (integrable_centered_inf_step _ x) (integrable_centered_inf_step _ x)]
  refine integral_congr_ae (.of_forall fun c => ?_)
  have h := val_inf_intervalProjection T (x.step c)
  have h' := CompleteValuedLattice.val_Icc T
  dsimp only
  rw [show (restrictInterval b a x).step c = intervalProjection b a (x.step c) from rfl]
  split_ifs <;> linarith

theorem firstMoment_restrictInterval (x : LatticeFiltration L) : (restrictInterval b a x).firstMoment = coneInner (indicatorFiltration a) x - coneInner (indicatorFiltration b) x := by
  rw [← coneInner_indicator_top, coneInner_indicator_restrictInterval]
  rfl

variable {x x' : LatticeFiltration L}

end Icc

end LinearSystems.LatticeFiltration.IndicatorProof
end

end RationalAbcReading.LocalGeometry
end
