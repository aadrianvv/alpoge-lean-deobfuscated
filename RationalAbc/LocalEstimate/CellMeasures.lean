import RationalAbc.LocalEstimate.FiltrationMeasures

/-!
# Realizing a family of upper tails as one measure

P.M82246 starts with a finite measure on the reals whose identity
function is square-integrable. Suppose the values of an antitone
lattice family agree with its upper tails, and the total value equals
its mass. Continuity of measures gives left continuity and the correct
endpoints of the family. The layer cake formula for the positive part
and for its reflection gives the two integrability conditions. Separate
lemmas detect splitting across disjoint lattice elements by value.

P.M94229 constructs a measure on Ω × ℝ from an antitone family m(a) of
measures dominated by ν. Their masses must be the upper tails of a
finite real measure with the same total mass as ν. Draw an auxiliary
coordinate in (0,1) and compare it with the Radon–Nikodym derivatives
of m(a) relative to ν. Rational cuts of those subgraphs define a
measurable real coordinate. For each fixed a, the set where that
coordinate is at least a agrees almost everywhere with the corresponding
subgraph. Pushing forward the product measure gives the required first
marginal and all rectangles E × [a,∞).
-/

noncomputable section
namespace RationalAbcReading.LocalGeometry

-- Project 11 · P.M82246
section
open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
namespace LinearSystems.CellConstruction
variable {L : Type*} [CompleteValuedLattice L]

section RealTails
variable {ρ : Measure ℝ} [IsFiniteMeasure ρ]

private theorem tendsto_real_iInter {s : ℕ → Set ℝ} (hs : ∀ n, MeasurableSet (s n)) (anti : Antitone s) :
    Tendsto (fun n => ρ.real (s n)) atTop (𝓝 (ρ.real (⋂ n, s n))) :=
  (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp
    (tendsto_measure_iInter_atTop (fun n => (hs n).nullMeasurableSet) anti ⟨0, measure_ne_top _ _⟩)

theorem tendsto_tail_from_left (a : ℝ) :
    Tendsto (fun n : ℕ => ρ.real (Ici (a - 1 / (n + 1)))) atTop (𝓝 (ρ.real (Ici a))) := by
  have e : ⋂ n : ℕ, Ici (a - 1 / (n + 1)) = Ici a := by
    ext t
    simp only [mem_iInter, mem_Ici]
    refine ⟨fun h => le_of_forall_pos_le_add fun ε hε => ?_, fun h n => ?_⟩
    · obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
      linarith [h n]
    · linarith [Nat.one_div_pos_of_nat (α := ℝ) (n := n)]
  rw [← e]
  refine tendsto_real_iInter (fun _ => measurableSet_Ici) fun m n h => Ici_subset_Ici.2 ?_
  exact sub_le_sub_left (Nat.one_div_le_one_div h) a

theorem tendsto_tail_zero : Tendsto (fun n : ℕ => ρ.real (Ici (n : ℝ))) atTop (𝓝 0) := by
  have e : ⋂ n : ℕ, Ici (n : ℝ) = ∅ := eq_empty_of_forall_notMem fun t ht => by
    obtain ⟨n, hn⟩ := exists_nat_gt t
    exact hn.not_ge (mem_iInter.1 ht n)
  have := tendsto_real_iInter (ρ := ρ) (s := fun n : ℕ => Ici (n : ℝ)) (fun _ => measurableSet_Ici)
    fun m n h => Ici_subset_Ici.2 (Nat.cast_le.2 h)
  rwa [e, measureReal_empty] at this

theorem tendsto_tail_full : Tendsto (fun n : ℕ => ρ.real (Ici (-n : ℝ))) atTop (𝓝 (ρ.real univ)) := by
  have e : ⋃ n : ℕ, Ici (-n : ℝ) = univ := eq_univ_of_forall fun t => by
    obtain ⟨n, hn⟩ := exists_nat_ge (-t)
    exact mem_iUnion.2 ⟨n, by simp only [mem_Ici]; linarith⟩
  rw [← e]
  exact (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp
    (tendsto_measure_iUnion_atTop fun m n h => Ici_subset_Ici.2 (neg_le_neg (Nat.cast_le.2 h)))

private theorem integrableOn_mul_tail {f : ℝ → ℝ} (hf : Measurable f) (h : MemLp f 2 ρ) :
    IntegrableOn (fun t => t * ρ.real {a | t ≤ f a}) (Ioi 0) := by
  have anti : Antitone fun t => ρ.real {a | t ≤ f a} :=
    fun s t hst => measureReal_mono fun a ha => le_trans hst ha
  refine ⟨(measurable_id.mul anti.measurable).aestronglyMeasurable, ?_⟩
  have pos : Measurable fun a => max (f a) 0 := hf.max measurable_const
  have hLayerCake := lintegral_rpow_eq_lintegral_meas_le_mul ρ (f := fun a => max (f a) 0)
    (ae_of_all _ fun a => le_max_right _ 0) pos.aemeasurable two_pos
  have fin : ∫⁻ a, ENNReal.ofReal (max (f a) 0 ^ (2 : ℝ)) ∂ρ < ∞ := by
    refine lt_of_le_of_lt (lintegral_mono fun a => ENNReal.ofReal_le_ofReal ?_) h.integrable_sq.lintegral_lt_top
    rw [Real.rpow_two, ← sq_abs (f a)]
    exact pow_le_pow_left₀ (le_max_right _ _) (max_le (le_abs_self _) (abs_nonneg _)) 2
  rw [hLayerCake] at fin
  have hTailFinite := ENNReal.lt_top_of_mul_ne_top_right fin.ne (by simp)
  rw [hasFiniteIntegral_iff_ofReal (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht =>
    mul_nonneg (le_of_lt ht) measureReal_nonneg)]
  refine lt_of_eq_of_lt (setLIntegral_congr_fun measurableSet_Ioi fun t ht => ?_) hTailFinite
  have e : {a | t ≤ max (f a) 0} = {a | t ≤ f a} := by
    ext a
    simp [(mem_Ioi.1 ht).not_ge]
  rw [e, ENNReal.ofReal_mul (le_of_lt ht), ofReal_measureReal, mul_comm]
  norm_num
end RealTails

theorem isFiltration_of_tail {s : ℝ → L} (anti : Antitone s) (ρ : Measure ℝ) [IsFiniteMeasure ρ]
    (hρ : MemLp (fun a : ℝ => a) 2 ρ) (hTail : ∀ a, val (s a) = ρ.real (Ici a)) (hm : totalValue L = ρ.real univ) :
    IsFiltration s := by
  have hValueAnti : Antitone fun a => val (s a) := fun a b h => ValuedLattice.val_mono (anti h)
  refine ⟨anti, fun a => ?_, ?_, ?_, ?_, ?_⟩
  · refine ValuedLattice.eq_of_le_of_val_le (le_iInf₂ fun b hb => anti (le_of_lt hb)) ?_
    rw [hTail]
    refine ge_of_tendsto' (tendsto_tail_from_left a) fun n => ?_
    rw [← hTail]
    exact ValuedLattice.val_mono (iInf₂_le (a - 1 / (n + 1)) (sub_lt_self a Nat.one_div_pos_of_nat))
  · refine CompleteValuedLattice.eq_top_of_total_le ?_
    rw [hm]
    exact le_of_tendsto' tendsto_tail_full fun n => (hTail _).ge.trans (ValuedLattice.val_mono (le_iSup s _))
  · exact CompleteValuedLattice.eq_bot_of_val_nonpos (ge_of_tendsto' (tendsto_tail_zero (ρ := ρ)) fun n =>
      (ValuedLattice.val_mono (iInf_le s _)).trans (hTail _).le)
  · simp only [hTail]
    exact integrableOn_mul_tail measurable_id hρ
  · have neg : IntegrableOn (fun t => -t * ρ.real {a | -t ≤ -a}) (Iio 0) := by
      have h := integrableOn_mul_tail measurable_neg hρ.neg
      rw [← neg_zero] at h
      exact h.comp_neg_Iio
    refine Integrable.mono' neg (measurable_id.mul (measurable_const.sub hValueAnti.measurable)).aestronglyMeasurable
      (ae_restrict_of_forall_mem measurableSet_Iio fun a ha => ?_)
    rw [Real.norm_of_nonpos (mul_nonpos_of_nonpos_of_nonneg (le_of_lt ha) (sub_nonneg.2 (CompleteValuedLattice.val_le_total _))),
      ← neg_mul, hTail, hm, ← measureReal_compl measurableSet_Ici, compl_Ici]
    refine mul_le_mul_of_nonneg_left (measureReal_mono fun t ht => ?_) (neg_nonneg.2 (le_of_lt ha))
    exact neg_le_neg (Set.mem_Iio.mp ht).le

theorem val_inf_add_le_of_disjoint {A B : L} (h : Disjoint A B) (S : L) : val (S ⊓ A) + val (S ⊓ B) ≤ val (S ⊓ (A ⊔ B)) := by
  have := ValuedLattice.val_inf_add_le_val_inf_sup S A B
  rwa [h.eq_bot, inf_bot_eq, CompleteValuedLattice.val_bot, add_zero] at this

theorem split_iff_val_le {A B : L} (h : Disjoint A B) (S : L) :
    S = S ⊓ A ⊔ S ⊓ B ↔ val S ≤ val (S ⊓ A) + val (S ⊓ B) := by
  have parts : val (S ⊓ A ⊔ S ⊓ B) = val (S ⊓ A) + val (S ⊓ B) := by
    have := ValuedLattice.valuation_sup_add_inf (S ⊓ A) (S ⊓ B)
    rwa [(h.mono inf_le_right inf_le_right).eq_bot, CompleteValuedLattice.val_bot, add_zero] at this
  rw [← parts]
  exact ⟨fun e => (congrArg val e).le,
    fun e => (ValuedLattice.eq_of_le_of_val_le (sup_le inf_le_left inf_le_left) e).symm⟩

theorem split_inf {A B S T : L} (h : Disjoint A B) (hS : S = S ⊓ A ⊔ S ⊓ B) (hT : T = T ⊓ A ⊔ T ⊓ B) :
    S ⊓ T = S ⊓ T ⊓ A ⊔ S ⊓ T ⊓ B := by
  rw [split_iff_val_le h] at *
  have hA := ValuedLattice.val_inf_add_le_val_inf_sup A S T
  have hB := ValuedLattice.val_inf_add_le_val_inf_sup B S T
  have sup := (val_inf_add_le_of_disjoint h (S ⊔ T)).trans (ValuedLattice.val_mono inf_le_left)
  have := ValuedLattice.valuation_sup_add_inf S T
  simp only [inf_comm A, inf_comm B] at hA hB
  linarith

end LinearSystems.CellConstruction
end

-- Project 11 · P.M94229
section
open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
namespace LinearSystems.CellConstruction

section Level
variable {X : Type*} [MeasurableSpace X] {P : Measure X} [IsFiniteMeasure P] {A : ℝ → Set X}
  {ρ : Measure ℝ} [IsFiniteMeasure ρ]

open Classical in
private def thresholdSup (A : ℝ → Set X) (p : X) : EReal := ⨆ q : ℚ, if p ∈ A q then ((q : ℝ) : EReal) else ⊥

private theorem measurable_thresholdSup (hA : ∀ a, MeasurableSet (A a)) : Measurable (thresholdSup A) :=
  Measurable.iSup fun q => Measurable.ite (hA q) measurable_const measurable_const

omit [MeasurableSpace X] in
private theorem le_thresholdSup {p : X} {q : ℚ} (h : p ∈ A q) : ((q : ℝ) : EReal) ≤ thresholdSup A p :=
  le_iSup_of_le q (ite_eq_left h).ge

omit [MeasurableSpace X] in
private theorem exists_rat_of_lt_thresholdSup {p : X} {a : ℝ} (h : (a : EReal) < thresholdSup A p) : ∃ q : ℚ, a < q ∧ p ∈ A q := by
  obtain ⟨q, hq⟩ := lt_iSup_iff.1 h
  split_ifs at hq with hp
  exacts [⟨q, EReal.coe_lt_coe_iff.1 hq, hp⟩, absurd hq not_lt_bot]

private theorem ae_thresholdSup_ne_bot (hA : ∀ a, MeasurableSet (A a)) (hρ : ∀ a, P.real (A a) = ρ.real (Ici a))
    (hu : P.real univ = ρ.real univ) : ∀ᵐ p ∂P, thresholdSup A p ≠ ⊥ := by
  have null : P.real {p | thresholdSup A p = ⊥} ≤ 0 := by
    have lim := (tendsto_tail_full (ρ := ρ)).const_sub (ρ.real univ)
    rw [sub_self] at lim
    refine ge_of_tendsto' lim fun n => ?_
    rw [← hρ, ← hu, ← measureReal_compl (hA _)]
    refine measureReal_mono fun p hp hn => ?_
    have := le_thresholdSup (A := A) (q := -n) (by simpa using hn)
    rw [show thresholdSup A p = ⊥ from hp] at this
    exact EReal.coe_ne_bot _ (le_bot_iff.1 this)
  simpa [ae_iff] using (measureReal_eq_zero_iff).1 (null.antisymm measureReal_nonneg)

omit [IsFiniteMeasure P] in
private theorem ae_mem_of_lt_thresholdSup (anti : ∀ a b, a ≤ b → A b ≤ᵐ[P] A a) (a : ℝ) :
    ∀ᵐ p ∂P, (a : EReal) < thresholdSup A p → p ∈ A a := by
  have all : ∀ᵐ p ∂P, ∀ q : ℚ, a < q → p ∈ A q → p ∈ A a :=
    ae_all_iff.2 fun q => eventually_imp_distrib_left.2 fun h => anti a q h.le
  filter_upwards [all] with p hp h
  obtain ⟨q, hq, mem⟩ := exists_rat_of_lt_thresholdSup h
  exact hp q hq mem

private theorem ae_thresholdSup_ne_top (anti : ∀ a b, a ≤ b → A b ≤ᵐ[P] A a) (hρ : ∀ a, P.real (A a) = ρ.real (Ici a)) :
    ∀ᵐ p ∂P, thresholdSup A p ≠ ⊤ := by
  have null : P.real {p | thresholdSup A p = ⊤} ≤ 0 := by
    refine ge_of_tendsto' (tendsto_tail_zero (ρ := ρ)) fun n => ?_
    rw [← hρ]
    refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
    filter_upwards [ae_mem_of_lt_thresholdSup anti n] with p hp h
    exact hp (lt_of_lt_of_eq (EReal.coe_lt_top _) (Eq.symm h))
  simpa [ae_iff] using (measureReal_eq_zero_iff).1 (null.antisymm measureReal_nonneg)

theorem exists_measurable_rational_cut (hA : ∀ a, MeasurableSet (A a)) (anti : ∀ a b, a ≤ b → A b ≤ᵐ[P] A a)
    (hρ : ∀ a, P.real (A a) = ρ.real (Ici a)) (hu : P.real univ = ρ.real univ) :
    ∃ T : X → ℝ, Measurable T ∧ ∀ a, {p | a ≤ T p} =ᵐ[P] A a := by
  have hMeasurable : Measurable fun p => (thresholdSup A p).toReal := (measurable_thresholdSup hA).ereal_toReal
  have real : ∀ᵐ p ∂P, ((thresholdSup A p).toReal : EReal) = thresholdSup A p := by
    filter_upwards [ae_thresholdSup_ne_bot hA hρ hu, ae_thresholdSup_ne_top anti hρ] with p hb ht using EReal.coe_toReal ht hb
  refine ⟨_, hMeasurable, fun a => (ae_eq_of_ae_subset_of_measure_ge ?_ ?_ (hA a).nullMeasurableSet
    (measure_ne_top _ _)).symm⟩
  · have all : ∀ᵐ p ∂P, ∀ q : ℚ, q < a → p ∈ A a → p ∈ A q :=
      ae_all_iff.2 fun q => eventually_imp_distrib_left.2 fun h => anti q a h.le
    filter_upwards [all, real] with p hp e mem
    refine le_of_forall_lt_imp_le_of_dense fun b hb => ?_
    obtain ⟨q, h₁, h₂⟩ := exists_rat_btwn hb
    exact h₁.le.trans (EReal.coe_le_coe_iff.1 ((le_thresholdSup (hp q h₂ mem)).trans e.ge))
  · refine (ENNReal.toReal_le_toReal (measure_ne_top _ _) (measure_ne_top _ _)).1 ?_
    change P.real _ ≤ P.real _
    rw [hρ]
    refine ge_of_tendsto' (tendsto_tail_from_left a) fun n => ?_
    rw [← hρ]
    refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
    filter_upwards [ae_mem_of_lt_thresholdSup anti (a - 1 / (n + 1)), real] with p hp e h
    refine hp (lt_of_lt_of_eq (EReal.coe_lt_coe_iff.2 ?_) e)
    exact (sub_lt_self a Nat.one_div_pos_of_nat).trans_le h
end Level

variable {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω} [IsFiniteMeasure ν]

private def rnDerivSubgraph (m ν : Measure Ω) : Set (Ω × ℝ) := {p | ENNReal.ofReal p.2 < m.rnDeriv ν p.1}

omit [IsFiniteMeasure ν] in
private theorem measurableSet_rnDerivSubgraph (m : Measure Ω) : MeasurableSet (rnDerivSubgraph m ν) :=
  measurableSet_lt (by fun_prop) (by fun_prop)

private theorem volume_subgraph_fiber {r : ℝ≥0∞} (hr : r ≤ 1) :
    volume.restrict (Ioo (0 : ℝ) 1) {u | ENNReal.ofReal u < r} = r := by
  lift r to ℝ≥0 using (hr.trans_lt ENNReal.one_lt_top).ne
  have e : {u | ENNReal.ofReal u < r} ∩ Ioo (0 : ℝ) 1 = Ioo 0 (r : ℝ) := by
    ext u
    have hr' : (r : ℝ) ≤ 1 := by exact_mod_cast hr
    simp only [mem_inter_iff, mem_ofPred_eq, mem_Ioo]
    constructor
    · exact fun h => ⟨h.2.1, (ENNReal.ofReal_lt_coe_iff h.2.1.le).1 h.1⟩
    · exact fun h => ⟨(ENNReal.ofReal_lt_coe_iff h.1.le).2 h.2, h.1, h.2.trans_le hr'⟩
  rw [Measure.restrict_apply' measurableSet_Ioo, e]
  simp

private theorem measure_rnDerivSubgraph {m : Measure Ω} (h : m ≤ ν) {E : Set Ω} (hE : MeasurableSet E) :
    ν.prod (volume.restrict (Ioo (0 : ℝ) 1)) (Prod.fst ⁻¹' E ∩ rnDerivSubgraph m ν) = m E := by
  have := isFiniteMeasure_of_le ν h
  rw [Measure.prod_apply ((measurable_fst hE).inter (measurableSet_rnDerivSubgraph m)),
    ← Measure.setLIntegral_rnDeriv (Measure.absolutelyContinuous_of_le h), ← lintegral_indicator hE]
  refine lintegral_congr_ae ?_
  filter_upwards [Measure.rnDeriv_le_one_of_le h] with ω hω
  by_cases hE : ω ∈ E
  · rw [indicator_of_mem hE, ← volume_subgraph_fiber hω]
    congr 1
    ext u
    simp [rnDerivSubgraph, hE]
  · rw [indicator_of_notMem hE, preimage_inter]
    exact measure_mono_null (t := ∅) (fun u hu => hE hu.1) measure_empty

-- At each level the vertical extent of the subgraph is the density.
theorem exists_measure_of_antitone_tails {m : ℝ → Measure Ω} (hle : ∀ a, m a ≤ ν) (anti : Antitone m) {ρ : Measure ℝ}
    [IsFiniteMeasure ρ] (hρ : ∀ a, (m a).real univ = ρ.real (Ici a)) (hu : ν.real univ = ρ.real univ) :
    ∃ μ : Measure (Ω × ℝ), μ.map Prod.fst = ν ∧ ∀ E a, MeasurableSet E → μ (E ×ˢ Ici a) = m a E := by
  have : IsProbabilityMeasure (volume.restrict (Ioo (0 : ℝ) 1)) := ⟨by simp⟩
  have := fun a => isFiniteMeasure_of_le ν (hle a)
  set P := ν.prod (volume.restrict (Ioo (0 : ℝ) 1))
  have fst : P.map Prod.fst = ν := by simp [P]
  have mono : ∀ a b, a ≤ b → rnDerivSubgraph (m b) ν ≤ᵐ[P] rnDerivSubgraph (m a) ν := fun a b h => by
    have le : (m b).rnDeriv ν ≤ᵐ[ν] (m a).rnDeriv ν :=
      ae_le_of_forall_setLIntegral_le_of_sigmaFinite (Measure.measurable_rnDeriv _ _) fun s _ _ => by
        rw [Measure.setLIntegral_rnDeriv (Measure.absolutelyContinuous_of_le (hle a)),
          Measure.setLIntegral_rnDeriv (Measure.absolutelyContinuous_of_le (hle b))]
        exact anti h s
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae le] with p hp mem using lt_of_lt_of_le mem hp
  obtain ⟨T, hT, level⟩ := exists_measurable_rational_cut (P := P) (fun a => measurableSet_rnDerivSubgraph (m a)) mono
    (fun a => by rw [← hρ, Measure.real, Measure.real, ← measure_rnDerivSubgraph (hle a) .univ]; simp [P])
    (by rw [← hu, ← fst, map_measureReal_apply measurable_fst .univ, preimage_univ])
  have pair : Measurable fun p : Ω × ℝ => (p.1, T p) := measurable_fst.prodMk hT
  refine ⟨P.map fun p => (p.1, T p), ?_, fun E a hE => ?_⟩
  · rw [Measure.map_map measurable_fst pair]
    exact fst
  · rw [Measure.map_apply pair (hE.prod measurableSet_Ici), ← measure_rnDerivSubgraph (hle a) hE]
    exact measure_congr (ae_eq_set_inter (ae_eq_refl _) (level a))

-- On each slice the function differs from its lower bound by less than δ.
omit [IsFiniteMeasure ν] in
theorem measure_shifted_tail_le {μ : Measure (Ω × ℝ)} {g : Ω → ℝ} (hg : Measurable g) {b δ : ℝ} (hδ : 0 < δ)
    (h : ∀ s E, MeasurableSet E → (∀ ω ∈ E, s ≤ g ω) → μ (E ×ˢ Ici (b - s)) ≤ ν E) {E : Set Ω}
    (hE : MeasurableSet E) : μ {p | p.1 ∈ E ∧ b + δ ≤ p.2 + g p.1} ≤ ν E := by
  let slice : ℤ → Set Ω := fun k => E ∩ (fun ω => ⌊g ω / δ⌋) ⁻¹' {k}
  have hMeasurable : ∀ k, MeasurableSet (slice k) := fun k =>
    hE.inter ((hg.div_const δ).floor (measurableSet_singleton k))
  have disjointSlices : Pairwise (Function.onFun Disjoint slice) := fun k l hDistinct =>
    disjoint_left.2 fun ω hk hl => hDistinct (hk.2.symm.trans hl.2)
  have cover : ⋃ k, slice k = E :=
    Subset.antisymm (iUnion_subset fun _ => inter_subset_left) fun ω hω => mem_iUnion.2 ⟨_, hω, rfl⟩
  calc μ {p | p.1 ∈ E ∧ b + δ ≤ p.2 + g p.1} ≤ μ (⋃ k : ℤ, slice k ×ˢ Ici (b - k * δ)) := by
        refine measure_mono fun p hp => mem_iUnion.2 ⟨⌊g p.1 / δ⌋, ⟨hp.1, rfl⟩, ?_⟩
        have := (div_lt_iff₀ hδ).1 (Int.lt_floor_add_one (g p.1 / δ))
        simp only [mem_Ici]
        linarith [hp.2]
    _ ≤ ∑' k, ν (slice k) := by
        refine (measure_iUnion_le _).trans (ENNReal.tsum_le_tsum fun k => h _ _ (hMeasurable k) fun ω hω => ?_)
        rw [← show ⌊g ω / δ⌋ = k from hω.2]
        exact (le_div_iff₀ hδ).1 (Int.floor_le _)
    _ = ν E := by rw [← measure_iUnion disjointSlices hMeasurable, cover]

end LinearSystems.CellConstruction
end

end RationalAbcReading.LocalGeometry
end
