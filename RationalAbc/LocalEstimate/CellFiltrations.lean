import RationalAbc.LocalEstimate.GeometryModel
import RationalAbc.LocalEstimate.CellMeasures
import RationalAbc.LocalEstimate.FiltrationApproximation
import RationalAbc.LocalEstimate.ConeEmbedding
import RationalAbc.LocalEstimate.MomentBounds

/-!
# L² functions as filtrations, and a joint extension

P.M25147. The record MeasureLattice and its elementary cell laws are in
GeometryModel. A cell represents a measurable set inside the lattice and
its value is the measure of that set. For a square-integrable real function
f, take as the step at a the cell of {ω | a ≤ f ω}. Changing a measurable
representative on a null set leaves every step unchanged.

The joint measure of the filtrations for f and g is the law of (f,g).
The squared distance formula therefore gives an isometry. The cone
embedding lemma turns sums into doubled midpoints and inner products
into the cone pairing.

An element S respects cells if it splits over every measurable set and
its complement. The values of its intersections with the cells give a
measure dominated by the base measure. Pairing the indicator of S with
the filtration of f integrates f against that measure. Conversely,
cancellation for f and −f detects splitting by testing set indicators
at the non-atom 1/2.

For a filtration z whose every step respects cells, the construction
couples the base point ω to a second coordinate t with the distribution
of z. One measure works for every pair f,g. The joint law of the
filtration of f and z shifted by the filtration of g is then the law of
(f(ω), t + g(ω)). The last two definitions transport the cell model by
a value-preserving bounded lattice homomorphism or a measurable map.
-/

noncomputable section
namespace RationalAbcReading.LocalGeometry
open RationalAbcReading.Lifts

-- Project 11 · P.M25147
section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
namespace LinearSystems
universe u

namespace MeasureLattice

variable {Ω : Type*} [MeasurableSpace Ω] {L : Type*} [CompleteValuedLattice L] (C : MeasureLattice Ω L)
open MetricCone LatticeFiltration

private theorem cell_mono {E F : Set Ω} (hE : MeasurableSet E) (hF : MeasurableSet F) (h : E ⊆ F) :
    C.cell E ≤ C.cell F := C.cell_mono_ae hE hF h.eventuallyLE

private theorem cell_eq_of_ae_eq {E F : Set Ω} (hE : MeasurableSet E) (hF : MeasurableSet F) (h : E =ᵐ[C.ν] F) :
    C.cell E = C.cell F := (C.cell_mono_ae hE hF h.le).antisymm (C.cell_mono_ae hF hE h.symm.le)

private theorem totalValue_eq_mass : totalValue L = C.ν.real Set.univ := by rw [totalValue, ← C.cellUniv, C.valCell _ .univ]

theorem cell_iUnion {E : ℕ → Set Ω} (hE : ∀ n, MeasurableSet (E n)) : C.cell (⋃ n, E n) = ⨆ n, C.cell (E n) := by
  have hMeasurable : ∀ n, MeasurableSet (Set.accumulate E n) := fun n => .biUnion (Set.to_countable _) fun k _ => hE k
  have finite : ∀ n, C.cell (Set.accumulate E n) ≤ ⨆ n, C.cell (E n) := fun n => by
    induction n with
    | zero => rw [Set.accumulate_zero_nat]; exact le_iSup (fun n => C.cell (E n)) 0
    | succ n ih =>
      rw [Set.accumulate_succ, C.cellUnion _ _ (hMeasurable n) (hE _)]
      exact sup_le ih (le_iSup (fun n => C.cell (E n)) _)
  refine (ValuedLattice.eq_of_le_of_val_le (iSup_le fun n => C.cell_mono (hE n) (.iUnion hE) (Set.subset_iUnion E n))
    ?_).symm
  rw [C.valCell _ (.iUnion hE)]
  refine le_of_tendsto' ((ENNReal.tendsto_toReal (measure_ne_top _ _)).comp tendsto_measure_iUnion_accumulate)
    fun n => ?_
  exact (C.valCell _ (hMeasurable n)).ge.trans (ValuedLattice.val_mono (finite n))

theorem cell_iInter {E : ℕ → Set Ω} (hE : ∀ n, MeasurableSet (E n)) : C.cell (⋂ n, E n) = ⨅ n, C.cell (E n) := by
  have hMeasurable : ∀ n, MeasurableSet (Set.dissipate E n) := fun n => .biInter (Set.to_countable _) fun k _ => hE k
  have finite : ∀ n, ⨅ n, C.cell (E n) ≤ C.cell (Set.dissipate E n) := fun n => by
    induction n with
    | zero => rw [Set.dissipate_zero_nat]; exact iInf_le (fun n => C.cell (E n)) 0
    | succ n ih =>
      rw [Set.dissipate_succ, C.cellInter _ _ (hMeasurable n) (hE _)]
      exact le_inf ih (iInf_le (fun n => C.cell (E n)) _)
  refine ValuedLattice.eq_of_le_of_val_le (le_iInf fun n => C.cell_mono (.iInter hE) (hE n) (Set.iInter_subset E n)) ?_
  rw [C.valCell _ (.iInter hE), ← Set.iInter_dissipate]
  refine ge_of_tendsto' ((ENNReal.tendsto_toReal (measure_ne_top _ _)).comp (tendsto_measure_iInter_atTop
    (fun n => (hMeasurable n).nullMeasurableSet) Set.antitone_dissipate ⟨0, measure_ne_top _ _⟩)) fun n => ?_
  exact (ValuedLattice.val_mono (finite n)).trans (C.valCell _ (hMeasurable n)).le

private theorem isFiltration_of_measurable {g : Ω → ℝ} (hg : Measurable g) (h : MemLp g 2 C.ν) :
    IsFiltration fun a => C.cell {ω | a ≤ g ω} := by
  refine CellConstruction.isFiltration_of_tail (fun a b hab => C.cell_mono (hg measurableSet_Ici) (hg measurableSet_Ici)
    fun ω hω => hab.trans hω) (C.ν.map g) ?_ (fun a => ?_) ?_
  · exact (memLp_map_measure_iff aestronglyMeasurable_id hg.aemeasurable).2 h
  · rw [map_measureReal_apply hg measurableSet_Ici]
    exact C.valCell _ (hg measurableSet_Ici)
  · rw [map_measureReal_apply hg .univ]
    exact C.totalValue_eq_mass

theorem valid_level_transform (f : Lp ℝ 2 C.ν) :
    IsFiltration fun a => C.cell {ω | a ≤ (Lp.aestronglyMeasurable f).mk f ω} :=
  C.isFiltration_of_measurable (Lp.aestronglyMeasurable f).measurable_mk
    ((Lp.memLp f).ae_eq (Lp.aestronglyMeasurable f).ae_eq_mk)

def levelFiltration (f : Lp ℝ 2 C.ν) : LatticeFiltration L := LatticeFiltration.ofLaws (fun a => C.cell {ω | a ≤ (Lp.aestronglyMeasurable f).mk f ω}) (C.valid_level_transform f)

theorem step_levelFiltration (f : Lp ℝ 2 C.ν) {g : Ω → ℝ} (hg : Measurable g) (h : f =ᵐ[C.ν] g) (a : ℝ) :
    (C.levelFiltration f).step a = C.cell {ω | a ≤ g ω} := by
  refine C.cell_eq_of_ae_eq ((Lp.aestronglyMeasurable f).measurable_mk measurableSet_Ici) (hg measurableSet_Ici) ?_
  filter_upwards [h, (Lp.aestronglyMeasurable f).ae_eq_mk] with ω h₁ h₂
  exact congrArg (a ≤ ·) (h₂.symm.trans h₁)

private theorem measurableSet_superlevel {g : Ω → ℝ} (hg : Measurable g) (a : ℝ) : MeasurableSet {ω | a ≤ g ω} := hg measurableSet_Ici

private theorem exists_measurable_representative (f : Lp ℝ 2 C.ν) : ∃ g : Ω → ℝ, Measurable g ∧ f =ᵐ[C.ν] g :=
  ⟨_, (Lp.aestronglyMeasurable f).measurable_mk, (Lp.aestronglyMeasurable f).ae_eq_mk⟩

private theorem aemeasurable_pair (f g : Lp ℝ 2 C.ν) : AEMeasurable (fun ω => (f ω, g ω)) C.ν :=
  (Lp.aestronglyMeasurable f).aemeasurable.prodMk (Lp.aestronglyMeasurable g).aemeasurable

theorem jointMeasure_levelFiltration (f g : Lp ℝ 2 C.ν) : jointMeasure (C.levelFiltration f) (C.levelFiltration g) = C.ν.map fun ω => (f ω, g ω) := by
  obtain ⟨f', hf, hfRep⟩ := C.exists_measurable_representative f
  obtain ⟨g', hg, eg⟩ := C.exists_measurable_representative g
  rw [Measure.map_congr (hfRep.prodMk eg)]
  refine jointMeasure_unique _ _ fun a b => ?_
  rw [map_measureReal_apply (hf.prodMk hg) (measurableSet_Ici.prod measurableSet_Ici), C.step_levelFiltration f hf hfRep,
    C.step_levelFiltration g hg eg, ← C.cellInter _ _ (measurableSet_superlevel hf a) (measurableSet_superlevel hg b), C.valCell _ ((measurableSet_superlevel hf a).inter (measurableSet_superlevel hg b))]
  rfl

theorem distribution_levelFiltration (f : Lp ℝ 2 C.ν) : (C.levelFiltration f).distribution = C.ν.map f := by
  rw [distribution, jointMeasure_levelFiltration, AEMeasurable.map_map_of_aemeasurable measurable_fst.aemeasurable (C.aemeasurable_pair f f)]
  rfl

theorem isometry_levelFiltration : Isometry C.levelFiltration := by
  refine .of_dist_eq fun f g => (sq_eq_sq₀ dist_nonneg dist_nonneg).1 ?_
  rw [dist_sq_eq_joint_integral, jointMeasure_levelFiltration, integral_map (C.aemeasurable_pair f g) (by fun_prop), dist_eq_norm,
    ← real_inner_self_eq_norm_sq, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_sub f g] with ω h
  rw [h, real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs, Pi.sub_apply]

theorem levelFiltration_zero : C.levelFiltration 0 = 0 := by
  ext a
  rw [C.step_levelFiltration 0 measurable_zero (Lp.coeFn_zero ..), step_zero]
  split_ifs with h <;> simp [h, C.cellUniv, C.cell_empty]

private theorem levelFiltration_formulas (f g : Lp ℝ 2 C.ν) : C.levelFiltration (f + g) = C.levelFiltration f ⊞₂ C.levelFiltration g ∧
    coneInner (C.levelFiltration f) (C.levelFiltration g) = inner ℝ f g ∧ ∀ a : ℝ≥0, C.levelFiltration ((a : ℝ) • f) = a • C.levelFiltration f :=
  ConeEmbedding.map_add_inner_smul (C := Set.univ) (fun _ _ _ => trivial) (fun _ _ _ _ => trivial)
    (fun v _ w _ => C.isometry_levelFiltration.dist_eq v w) C.levelFiltration_zero trivial trivial

theorem levelFiltration_add (f g : Lp ℝ 2 C.ν) : C.levelFiltration (f + g) = C.levelFiltration f ⊞₂ C.levelFiltration g := (C.levelFiltration_formulas f g).1

theorem levelFiltration_smul (c : ℝ≥0) (f : Lp ℝ 2 C.ν) : C.levelFiltration ((c : ℝ) • f) = c • C.levelFiltration f := (C.levelFiltration_formulas f f).2.2 c

theorem coneInner_levelFiltration (f g : Lp ℝ 2 C.ν) : coneInner (C.levelFiltration f) (C.levelFiltration g) = inner ℝ f g := (C.levelFiltration_formulas f g).2.1

theorem opposite_levelFiltration (f : Lp ℝ 2 C.ν) : IsOpposite (C.levelFiltration f) (C.levelFiltration (-f)) := by
  rw [IsOpposite, ← levelFiltration_add, add_neg_cancel, levelFiltration_zero]

theorem cancels_levelFiltration (f g : Lp ℝ 2 C.ν) : CancelsOnSteps (C.levelFiltration f) (C.levelFiltration (-f)) (C.levelFiltration g) :=
  ((C.opposite_levelFiltration f).cancelsOnSteps_iff _).2 (by rw [coneInner_levelFiltration, coneInner_levelFiltration, inner_neg_right, add_neg_cancel])

private theorem split_iff_val_le (S : L) {E : Set Ω} (hE : MeasurableSet E) :
    S = S ⊓ C.cell E ⊔ S ⊓ C.cell Eᶜ ↔ val S ≤ val (S ⊓ C.cell E) + val (S ⊓ C.cell Eᶜ) :=
  CellConstruction.split_iff_val_le (C.cell_isCompl hE).disjoint S

private theorem val_cell_le_split {S : L} {E F : Set Ω} (hE : MeasurableSet E) (hF : MeasurableSet F)
    (h : S = S ⊓ C.cell F ⊔ S ⊓ C.cell Fᶜ) :
    val (S ⊓ C.cell E) ≤ val (S ⊓ C.cell (E ∩ F)) + val (S ⊓ C.cell (E ∩ Fᶜ)) := by
  rw [C.cellInter E F hE hF, C.cellInter E _ hE hF.compl, ← inf_assoc, ← inf_assoc, ← C.split_iff_val_le _ hF]
  exact CellConstruction.split_inf (C.cell_isCompl hF).disjoint h (C.cell_isCellSplit hE F hF)

private theorem val_cell_union_ge (S : L) {E F : Set Ω} (hE : MeasurableSet E) (hF : MeasurableSet F)
    (h : Disjoint E F) : val (S ⊓ C.cell E) + val (S ⊓ C.cell F) ≤ val (S ⊓ C.cell (E ∪ F)) := by
  rw [C.cellUnion E F hE hF]
  exact CellConstruction.val_inf_add_le_of_disjoint (A := C.cell E) (B := C.cell F)
    (by rw [disjoint_iff, ← C.cellInter E F hE hF, h.inter_eq, C.cell_empty]) S

private theorem exists_dominated_measure {S : L} (h : C.RespectsCells S) : ∃ μ : Measure Ω, μ ≤ C.ν ∧
    ∀ E, MeasurableSet E → μ.real E = val (S ⊓ C.cell E) := by
  have le : ∀ E, MeasurableSet E → val (S ⊓ C.cell E) ≤ C.ν.real E :=
    fun E hE => (ValuedLattice.val_mono inf_le_right).trans (C.valCell E hE).le
  obtain ⟨μ, _, hμ⟩ := exists_measure_of_dominated_additive C.ν (fun E => val (S ⊓ C.cell E)) (fun _ _ => CompleteValuedLattice.val_nonneg _) le
    fun E F hE hF hDisjoint => by
      refine le_antisymm ?_ (C.val_cell_union_ge S hE hF hDisjoint)
      have := C.val_cell_le_split (hE.union hF) hE (h E hE)
      rwa [Set.union_inter_cancel_left, ← Set.sdiff_eq, Set.union_sdiff_cancel_left hDisjoint.le_bot] at this
  refine ⟨μ, Measure.le_iff.2 fun E hE => ?_, hμ⟩
  exact (ENNReal.toReal_le_toReal (measure_ne_top _ _) (measure_ne_top _ _)).1 ((hμ E hE).le.trans (le E hE))

private theorem coneInner_indicator_eq_integral_of_dominated {S : L} {μ : Measure Ω} (le : μ ≤ C.ν)
    (hμ : ∀ E, MeasurableSet E → μ.real E = val (S ⊓ C.cell E)) (f : Lp ℝ 2 C.ν) :
    coneInner (indicatorFiltration S) (C.levelFiltration f) = ∫ ω, f ω ∂μ := by
  have := isFiniteMeasure_of_le C.ν le
  obtain ⟨g, hg, e⟩ := C.exists_measurable_representative f
  have law : (restrictInterval ⊥ S (C.levelFiltration f)).distribution = μ.map g := distribution_eq_of_tail _ fun a => by
    rw [map_measureReal_apply hg measurableSet_Ici, CompleteValuedLattice.val_Icc, coe_step_restrict, CompleteValuedLattice.val_bot, sub_zero, sup_bot_eq,
      C.step_levelFiltration f hg e, inf_comm]
    exact hμ _ (measurableSet_superlevel hg a)
  have mean := firstMoment_restrictInterval ⊥ S (C.levelFiltration f)
  rw [indicator_bot, coneInner_zero_left, sub_zero, LatticeFiltration.firstMoment, law, integral_map hg.aemeasurable (by fun_prop)] at mean
  rw [← mean]
  exact integral_congr_ae ((Measure.absolutelyContinuous_of_le le).ae_eq e).symm

-- The reverse implication tests the indicator of a measurable set at level 1/2.
theorem respectsCells_iff_cancels (S : L) : C.RespectsCells S ↔ ∀ f, LatticeFiltration.CancelsOnIndicator (C.levelFiltration f) (C.levelFiltration (-f)) S := by
  refine ⟨fun h f => ?_, fun h E hE => ?_⟩
  · obtain ⟨μ, le, hμ⟩ := C.exists_dominated_measure h
    rw [LatticeFiltration.CancelsOnIndicator, C.coneInner_indicator_eq_integral_of_dominated le hμ, C.coneInner_indicator_eq_integral_of_dominated le hμ,
      integral_congr_ae ((Measure.absolutelyContinuous_of_le le).ae_le (Lp.coeFn_neg f))]
    simp only [Pi.neg_apply, integral_neg, add_neg_cancel]
  · let f : Lp ℝ 2 C.ν := indicatorConstLp 2 hE (measure_ne_top _ _) 1
    have hMeasurable : Measurable (E.indicator fun _ => (1 : ℝ)) := measurable_const.indicator hE
    have hfRep : f =ᵐ[C.ν] E.indicator fun _ => 1 := indicatorConstLp_coeFn
    have atom : (C.levelFiltration f).distribution {1 / 2} = 0 := by
      rw [distribution_levelFiltration, Measure.map_congr hfRep, Measure.map_apply hMeasurable (measurableSet_singleton _)]
      refine measure_mono_null (t := ∅) (fun ω hω => ?_) measure_empty
      by_cases h : ω ∈ E <;> norm_num [h] at hω
    have cut := ((C.opposite_levelFiltration f).cancelsOnIndicator_iff_split S).1 (h f) _ atom
    rw [C.step_levelFiltration f hMeasurable hfRep, C.step_levelFiltration (-f) hMeasurable.neg ((Lp.coeFn_neg f).trans hfRep.neg)] at cut
    convert cut using 4 <;> ext ω <;> by_cases h : ω ∈ E <;> norm_num [h]

private theorem respectsCells_step_box {z : LatticeFiltration L} (h : ∀ a, C.RespectsCells (z.step a)) (f : Lp ℝ 2 C.ν) (a : ℝ) :
    C.RespectsCells ((z ⊞₂ C.levelFiltration f).step a) :=
  (C.respectsCells_iff_cancels _).2 fun k =>
    (C.opposite_levelFiltration k).cancels_box (fun b => (C.respectsCells_iff_cancels _).1 (h b) k) (C.cancels_levelFiltration k f) a

section ShiftedLaw

variable {z : LatticeFiltration L} {μ : Measure (Ω × ℝ)} [IsFiniteMeasure μ]
  (hRect : ∀ E a, MeasurableSet E → μ.real (E ×ˢ Set.Ici a) = val (C.cell E ⊓ z.step a))
  (g : Lp ℝ 2 C.ν) {g' : Ω → ℝ} (hg : Measurable g') (eg : g =ᵐ[C.ν] g')

include hRect hg eg

private theorem distribution_shifted : (z ⊞₂ C.levelFiltration g).distribution = μ.map fun p => p.2 + g' p.1 := by
  have pair : jointMeasure z (C.levelFiltration g) = μ.map fun p => (p.2, g' p.1) := jointMeasure_unique _ _ fun a b => by
    rw [map_measureReal_apply (by fun_prop) (measurableSet_Ici.prod measurableSet_Ici), C.step_levelFiltration g hg eg, inf_comm,
      ← hRect _ _ (measurableSet_superlevel hg b)]
    exact congrArg _ (Set.ext fun p => and_comm)
  rw [distribution_box, pair, Measure.map_map (by fun_prop) (by fun_prop)]
  rfl

private theorem measure_shifted_cell_le (h : ∀ a, C.RespectsCells (z.step a)) {E : Set Ω} (hE : MeasurableSet E) (b : ℝ) :
    μ.real {p | p.1 ∈ E ∧ b ≤ p.2 + g' p.1} ≤ val (C.cell E ⊓ (z ⊞₂ C.levelFiltration g).step b) := by
  have below : ∀ δ > 0, μ.real {p | p.1 ∈ E ∧ b ≤ p.2 + g' p.1} ≤ val (C.cell E ⊓ (z ⊞₂ C.levelFiltration g).step (b - δ)) := by
    intro δ hδ
    obtain ⟨m, le, hm⟩ := C.exists_dominated_measure (C.respectsCells_step_box h g (b - δ))
    have := isFiniteMeasure_of_le C.ν le
    have hShifted := CellConstruction.measure_shifted_tail_le (μ := μ) (ν := m) hg (b := b - δ) hδ (fun s F hF hs => ?_) hE
    · rw [sub_add_cancel] at hShifted
      rw [inf_comm, ← hm E hE]
      exact ENNReal.toReal_mono (measure_ne_top _ _) hShifted
    refine (ENNReal.toReal_le_toReal (measure_ne_top _ _) (measure_ne_top _ _)).1 ((hRect F _ hF).le.trans ?_)
    refine le_trans (ValuedLattice.val_mono (le_inf ?_ inf_le_left)) (hm F hF).ge
    have add := inf_le_step_box z (C.levelFiltration g) (b - δ - s) s
    rw [sub_add_cancel, C.step_levelFiltration g hg eg] at add
    exact (le_inf inf_le_right (inf_le_left.trans (C.cell_mono hF (measurableSet_superlevel hg s) hs))).trans add
  have lim := ((CellConstruction.tendsto_tail_from_left (ρ := (z ⊞₂ C.levelFiltration g).distribution) b).sub_const
    (val ((z ⊞₂ C.levelFiltration g).step b))).const_add (val (C.cell E ⊓ (z ⊞₂ C.levelFiltration g).step b))
  simp only [distribution_Ici, sub_self, add_zero] at lim
  refine ge_of_tendsto' lim fun n => ?_
  have pos : (0 : ℝ) < 1 / (n + 1) := Nat.one_div_pos_of_nat
  linarith [below _ pos, ValuedLattice.val_inf_sub_le_of_le (C.cell E) ((z ⊞₂ C.levelFiltration g).anti (sub_le_self b pos.le))]

private theorem measure_shifted_cell (h : ∀ a, C.RespectsCells (z.step a)) {E : Set Ω} (hE : MeasurableSet E) (b : ℝ) :
    μ.real {p | p.1 ∈ E ∧ b ≤ p.2 + g' p.1} = val (C.cell E ⊓ (z ⊞₂ C.levelFiltration g).step b) := by
  have sum : Measurable fun p : Ω × ℝ => p.2 + g' p.1 := by fun_prop
  have inside := C.measure_shifted_cell_le hRect g hg eg h hE b
  have outside := C.measure_shifted_cell_le hRect g hg eg h hE.compl b
  have parts := (CellConstruction.val_inf_add_le_of_disjoint (C.cell_isCompl hE).disjoint ((z ⊞₂ C.levelFiltration g).step b)).trans
    (ValuedLattice.val_mono inf_le_left)
  have split := measureReal_inter_add_sdiff (μ := μ) (s := {p | b ≤ p.2 + g' p.1}) (measurable_fst hE)
  rw [← distribution_Ici, C.distribution_shifted hRect g hg eg, map_measureReal_apply sum measurableSet_Ici, inf_comm _ (C.cell E),
    inf_comm _ (C.cell Eᶜ)] at parts
  rw [Set.sdiff_eq, Set.inter_comm, Set.inter_comm _ (_ᶜ)] at split
  exact le_antisymm inside (le_of_add_le_add_right (parts.trans (split.ge.trans (add_le_add le_rfl outside))))

end ShiftedLaw

-- Assemble one measure from the dominated measures of all the steps of z.
theorem exists_joint_extension {z : LatticeFiltration L} (h : ∀ a, C.RespectsCells (z.step a)) : ∃ μ : Measure (Ω × ℝ), IsFiniteMeasure μ ∧
    μ.map Prod.fst = C.ν ∧ μ.map Prod.snd = z.distribution ∧
    (∀ E a, MeasurableSet E → μ.real (E ×ˢ Set.Ici a) = val (C.cell E ⊓ z.step a)) ∧
    ∀ f g : Lp ℝ 2 C.ν, jointMeasure (C.levelFiltration f) (z ⊞₂ C.levelFiltration g) = μ.map fun p => (f p.1, p.2 + g p.1) := by
  choose m le hm using fun a => C.exists_dominated_measure (h a)
  have := fun a => isFiniteMeasure_of_le C.ν (le a)
  have anti : Antitone m := fun a b hab => Measure.le_iff.2 fun E hE =>
    (ENNReal.toReal_le_toReal (measure_ne_top _ _) (measure_ne_top _ _)).1
      ((hm b E hE).le.trans ((ValuedLattice.val_mono (inf_le_inf_right _ (z.anti hab))).trans (hm a E hE).ge))
  obtain ⟨μ, fst, hμ⟩ := CellConstruction.exists_measure_of_antitone_tails le anti (ρ := z.distribution)
    (fun a => by rw [hm a _ .univ, C.cellUniv, inf_top_eq, distribution_Ici]) (by rw [distribution_univ, C.totalValue_eq_mass])
  have fin : IsFiniteMeasure μ := ⟨by
    rw [← Set.preimage_univ (f := Prod.fst), ← Measure.map_apply measurable_fst .univ, fst]
    exact measure_lt_top _ _⟩
  have hRect : ∀ E a, MeasurableSet E → μ.real (E ×ˢ Set.Ici a) = val (C.cell E ⊓ z.step a) := fun E a hE => by
    rw [Measure.real, hμ E a hE, inf_comm]
    exact hm a E hE
  refine ⟨μ, fin, fst, (distribution_eq_of_tail z fun a => ?_).symm, hRect, fun f g => ?_⟩
  · rw [map_measureReal_apply measurable_snd measurableSet_Ici, ← Set.univ_prod, hRect _ _ .univ, C.cellUniv,
      top_inf_eq]
  obtain ⟨f', hf, hfRep⟩ := C.exists_measurable_representative f
  obtain ⟨g', hg, eg⟩ := C.exists_measurable_representative g
  have e : (fun p : Ω × ℝ => (f p.1, p.2 + g p.1)) =ᵐ[μ] fun p => (f' p.1, p.2 + g' p.1) := by
    filter_upwards [ae_of_ae_map measurable_fst.aemeasurable
      (show ∀ᵐ ω ∂μ.map Prod.fst, f ω = f' ω ∧ g ω = g' ω by rw [fst]; exact hfRep.and eg)] with p hp
    rw [hp.1, hp.2]
  rw [Measure.map_congr e]
  refine jointMeasure_unique _ _ fun a b => ?_
  rw [map_measureReal_apply (by fun_prop) (measurableSet_Ici.prod measurableSet_Ici), C.step_levelFiltration f hf hfRep]
  exact C.measure_shifted_cell hRect g hg eg h (measurableSet_superlevel hf a) b

theorem shift_add_and_respectsCells {z : LatticeFiltration L} (h : ∀ a, C.RespectsCells (z.step a)) (f g : Lp ℝ 2 C.ν) :
    z ⊞₂ C.levelFiltration f ⊞₂ C.levelFiltration g = z ⊞₂ C.levelFiltration (f + g) ∧ ∀ a, C.RespectsCells ((z ⊞₂ C.levelFiltration f).step a) :=
  ⟨by rw [(C.opposite_levelFiltration g).box_assoc_right (fun a => (C.respectsCells_iff_cancels _).1 (h a) g) (C.cancels_levelFiltration g f), levelFiltration_add],
    C.respectsCells_step_box h f⟩

def mapLattice {L' : Type*} [CompleteValuedLattice L'] (φ : BoundedLatticeHom L L') (hVal : ∀ a, val (φ a) = val a) : MeasureLattice Ω L' where
  ν := C.ν
  fin := C.fin
  cell E := φ (C.cell E)
  cellUniv := by rw [C.cellUniv]; exact φ.map_top'
  cellInter E F hE hF := by rw [C.cellInter E F hE hF]; exact φ.map_inf' _ _
  cellUnion E F hE hF := by rw [C.cellUnion E F hE hF]; exact φ.map_sup' _ _
  valCell E hE := by rw [hVal, C.valCell E hE]

def pushforward {Ω' : Type*} [MeasurableSpace Ω'] (π : Ω → Ω') (hπ : Measurable π) : MeasureLattice Ω' L where
  ν := C.ν.map π
  fin := inferInstance
  cell E := C.cell (π ⁻¹' E)
  cellUniv := C.cellUniv
  cellInter E F hE hF := C.cellInter _ _ (hπ hE) (hπ hF)
  cellUnion E F hE hF := C.cellUnion _ _ (hπ hE) (hπ hF)
  valCell E hE := by rw [C.valCell _ (hπ hE), map_measureReal_apply hπ hE]

end MeasureLattice

end LinearSystems
end

end RationalAbcReading.LocalGeometry
end
