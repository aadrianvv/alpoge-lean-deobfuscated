import RationalAbc.LocalEstimate.CellFiltrations
import Mathlib.MeasureTheory.OuterMeasure.OfAddContent
import Mathlib.Order.PrimeIdeal
import Mathlib.Topology.Algebra.Module.Cardinality
/-!
# One real coordinate per pair of opposite filtrations

On the space of prime ideals of a Boolean algebra, each element b
gives a basic set of ideals omitting b. A decreasing sequence of
nonzero elements has a common point. This lets a finite additive
content on the algebra extend to a measure on these sets.

Apply the construction to the elements e of a closed sublattice K
with a complement e' in K such that every S in K splits over e and e'.
These elements form a Boolean algebra. For a family of opposite pairs
with mutual cancellation on steps, take K to consist of the elements
on which every pair cancels. All steps lie in its Boolean algebra.

Recover each real coordinate by its rational superlevel sets.
The extended-real representative is finite almost everywhere by the
two limits at infinity. Its negative represents the opposite filtration.
JointCells.exists_joint_cells works for any index type. The later
OrthogonalPairs wrapper assumes countability. For a finite family we
obtain square-integrable representatives and an isometry. The measure
is finite and its mass need not be one.
-/

noncomputable section
namespace RationalAbcReading.LocalGeometry
open RationalAbcReading.Lifts

-- Project 11 · P.M52006
section
open Filter Topology MeasureTheory Set
open scoped ENNReal
namespace LinearSystems.JointCells
variable {B : Type*} [BooleanAlgebra B]

def StonePoint (B : Type*) [BooleanAlgebra B] := {I : Order.Ideal B // I.IsPrime}

def basicSet (b : B) : Set (StonePoint B) := {I | b ∉ I.1}

theorem basicSet_top : basicSet (⊤ : B) = univ := eq_univ_of_forall fun I => I.2.toIsProper.top_notMem

theorem basicSet_bot : basicSet (⊥ : B) = ∅ := eq_empty_of_forall_notMem fun I h => h I.1.bot_mem

theorem basicSet_mono {a b : B} (h : a ≤ b) : basicSet a ⊆ basicSet b := fun I ha hb => ha (I.1.lower h hb)

theorem basicSet_sup (a b : B) : basicSet (a ⊔ b) = basicSet a ∪ basicSet b := by
  ext I
  simp only [basicSet, mem_ofPred_eq, mem_union, Order.Ideal.sup_mem_iff, not_and_or]

theorem basicSet_inf (a b : B) : basicSet (a ⊓ b) = basicSet a ∩ basicSet b :=
  (subset_inter (basicSet_mono inf_le_left) (basicSet_mono inf_le_right)).antisymm
    fun I h hab => (I.2.mem_or_mem hab).elim h.1 h.2

theorem basicSet_compl (a : B) : basicSet aᶜ = (basicSet a)ᶜ := by
  refine (IsCompl.compl_eq (.of_eq ?_ ?_)).symm
  · exact (basicSet_inf _ _).symm.trans (by rw [inf_compl_eq_bot, basicSet_bot, bot_eq_empty])
  · exact (basicSet_sup _ _).symm.trans (by rw [sup_compl_eq_top, basicSet_top, top_eq_univ])

theorem basicSet_sdiff (a b : B) : basicSet (a \ b) = basicSet a \ basicSet b := by
  rw [_root_.sdiff_eq, basicSet_inf, basicSet_compl, Set.sdiff_eq]

theorem exists_mem_basicSet_of_antitone {b : ℕ → B} (anti : Antitone b) (ne : ∀ n, b n ≠ ⊥) : ∃ I, ∀ n, I ∈ basicSet (b n) := by
  let I₀ : Order.Ideal B :=
    { carrier := {c | ∃ n, c ≤ (b n)ᶜ}
      lower' := fun _ _ h ⟨n, hn⟩ => ⟨n, h.trans hn⟩
      nonempty' := ⟨⊥, 0, bot_le⟩
      directed' := fun c ⟨m, hm⟩ d ⟨n, hn⟩ => ⟨(b (max m n))ᶜ, ⟨_, le_rfl⟩,
        hm.trans (compl_le_compl (anti (le_max_left m n))), hn.trans (compl_le_compl (anti (le_max_right m n)))⟩ }
  have proper : I₀.IsProper := Order.Ideal.isProper_of_notMem (p := ⊤) fun ⟨n, hn⟩ =>
    ne n (compl_eq_top.1 (top_le_iff.1 hn))
  obtain ⟨I, hI, max⟩ := proper.exists_le_maximal
  refine ⟨⟨I, max.isPrime⟩, fun n hn => max.toIsProper.top_notMem ?_⟩
  rw [← sup_compl_eq_top (x := b n)]
  exact Order.Ideal.sup_mem hn (hI ⟨n, le_rfl⟩)

theorem eq_bot_of_basicSet_empty {b : B} (h : basicSet b = ∅) : b = ⊥ := by
  by_contra ne
  obtain ⟨I, hI⟩ := exists_mem_basicSet_of_antitone (b := fun _ => b) antitone_const fun _ => ne
  exact notMem_empty I (h ▸ hI 0)

theorem le_of_basicSet_subset {a b : B} (h : basicSet a ⊆ basicSet b) : a ≤ b :=
  sdiff_eq_bot_iff.1 (eq_bot_of_basicSet_empty (by rw [basicSet_sdiff, Set.sdiff_eq_empty.2 h]))

theorem basicSet_injective : Function.Injective (basicSet : B → Set (StonePoint B)) :=
  fun _ _ h => (le_of_basicSet_subset h.le).antisymm (le_of_basicSet_subset h.ge)

theorem isSetRing_range_basicSet : IsSetRing (range (basicSet : B → Set (StonePoint B))) where
  empty_mem := ⟨⊥, basicSet_bot⟩
  union_mem := by rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩; exact ⟨_, basicSet_sup a b⟩
  sdiff_mem := by rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩; exact ⟨_, basicSet_sdiff a b⟩

instance instStoneMeasurable : MeasurableSpace (StonePoint B) := .generateFrom (range basicSet)

theorem measurableSet_basicSet (b : B) : MeasurableSet (basicSet b) := .basic _ ⟨b, rfl⟩

theorem exists_measure_of_finite_content (v : B → ℝ≥0∞) (bot : v ⊥ = 0) (add : ∀ a b, Disjoint a b → v (a ⊔ b) = v a + v b)
    (fin : ∀ a, v a ≠ ∞) : ∃ ν : Measure (StonePoint B), ∀ b, ν (basicSet b) = v b := by
  have inv : ∀ b : B, Function.invFun basicSet (basicSet b) = b := Function.leftInverse_invFun basicSet_injective
  let m : AddContent ℝ≥0∞ (range (basicSet : B → Set (StonePoint B))) :=
    isSetRing_range_basicSet.addContent_of_union (fun s => v (Function.invFun basicSet s))
      (by rw [← basicSet_bot, inv, bot]) (by
        rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩ h
        rw [← basicSet_sup, inv, inv, inv]
        exact add a b (disjoint_iff.2 (eq_bot_of_basicSet_empty (by rw [basicSet_inf, h.inter_eq]))))
  have hm : ∀ b, m (basicSet b) = v b := fun b => congrArg v (inv b)
  have sub : m.IsSigmaSubadditive := by
    refine isSigmaSubadditive_of_addContent_iUnion_eq_tsum isSetRing_range_basicSet fun f hf hU hd => ?_
    refine addContent_iUnion_eq_sum_of_tendsto_zero isSetRing_range_basicSet m ?_ ?_ hf hU hd
    · rintro _ ⟨a, rfl⟩
      exact hm a ▸ fin a
    · intro s hs anti empty
      choose b hb using hs
      obtain rfl : s = fun n => basicSet (b n) := funext fun n => (hb n).symm
      have hAnti : Antitone b := fun i j h => le_of_basicSet_subset (anti h)
      obtain ⟨n, hn⟩ : ∃ n, b n = ⊥ := by
        by_contra! ne
        obtain ⟨I, hI⟩ := exists_mem_basicSet_of_antitone hAnti ne
        exact notMem_empty I (empty ▸ mem_iInter.2 hI)
      refine tendsto_const_nhds.congr' (eventually_atTop.2 ⟨n, fun k hk => ?_⟩)
      dsimp only
      rw [hm, le_bot_iff.1 ((hAnti hk).trans_eq hn), bot]
  exact ⟨m.measure isSetRing_range_basicSet.isSetSemiring le_rfl sub, fun b =>
    (m.measure_eq isSetRing_range_basicSet.isSetSemiring rfl sub ⟨b, rfl⟩).trans (hm b)⟩

section Cells
variable {L : Type*} [CompleteValuedLattice L] (ι : BoundedLatticeHom B L)

theorem exists_measure_of_valuation : ∃ ν : Measure (StonePoint B), IsFiniteMeasure ν ∧ ∀ b, ν.real (basicSet b) = val (ι b) := by
  obtain ⟨ν, hν⟩ := exists_measure_of_finite_content (fun b => ENNReal.ofReal (val (ι b)))
    (by rw [BotHomClass.map_bot ι, CompleteValuedLattice.val_bot, ENNReal.ofReal_zero]) (fun a b h => by
      have e := ValuedLattice.valuation_sup_add_inf (ι a) (ι b)
      rw [← SupHomClass.map_sup ι, ← InfHomClass.map_inf ι, h.eq_bot, BotHomClass.map_bot ι, CompleteValuedLattice.val_bot,
        add_zero] at e
      rw [← ENNReal.ofReal_add (CompleteValuedLattice.val_nonneg _) (CompleteValuedLattice.val_nonneg _), ← e]) fun _ => ENNReal.ofReal_ne_top
  refine ⟨ν, ⟨?_⟩, fun b => ?_⟩
  · rw [← basicSet_top, hν]
    exact ENNReal.ofReal_lt_top
  · rw [Measure.real, hν, ENNReal.toReal_ofReal (CompleteValuedLattice.val_nonneg _)]

variable {ι} (inj : Function.Injective ι) {ν : Measure (StonePoint B)} [IsFiniteMeasure ν]
  (hν : ∀ b, ν.real (basicSet b) = val (ι b))
include inj hν

omit [IsFiniteMeasure ν] in
theorem eq_of_basicSet_ae_eq {a b : B} (h : basicSet a =ᵐ[ν] basicSet b) : a = b := by
  have le : ∀ {a b : B}, basicSet a ≤ᵐ[ν] basicSet b → a ≤ b := fun {a b} h => by
    refine sdiff_eq_bot_iff.1 (inj ((CompleteValuedLattice.eq_bot_of_val_nonpos ?_).trans ι.map_bot'.symm))
    rw [← hν, basicSet_sdiff, Measure.real, ae_le_set.1 h, ENNReal.toReal_zero]
  exact (le h.le).antisymm (le h.symm.le)

theorem ae_eq_basicSet (closed : ∀ b : ℕ → B, Monotone b → ∃ c, ι c = ⨆ n, ι (b n)) {E : Set (StonePoint B)}
    (hE : MeasurableSet E) : ∃ b, E =ᵐ[ν] basicSet b := by
  induction E, hE using MeasurableSpace.generateFrom_induction with
  | hC t ht => obtain ⟨b, rfl⟩ := ht; exact ⟨b, .rfl⟩
  | empty => exact ⟨⊥, by rw [basicSet_bot]⟩
  | compl t _ ih => obtain ⟨b, hb⟩ := ih; exact ⟨bᶜ, by rw [basicSet_compl]; exact hb.compl⟩
  | iUnion s _ ih =>
    choose b hb using ih
    have mono : Monotone (partialSups b) := (partialSups b).mono
    obtain ⟨c, hc⟩ := closed _ mono
    have le : ∀ n, partialSups b n ≤ c := fun n =>
      inf_eq_left.1 (inj ((ι.map_inf' _ _).trans
        (inf_eq_left.2 ((le_iSup (fun n => ι (partialSups b n)) n).trans hc.ge))))
    have union : ⋃ n, basicSet (b n) = ⋃ n, basicSet (partialSups b n) := by
      refine (iUnion_mono fun n => basicSet_mono (le_partialSups b n)).antisymm (iUnion_subset fun n => ?_)
      induction n with
      | zero => exact subset_iUnion (fun n => basicSet (b n)) 0
      | succ n ih =>
        rw [partialSups_add_one, basicSet_sup]
        exact union_subset ih (subset_iUnion (fun n => basicSet (b n)) _)
    have lim := (ENNReal.tendsto_toReal (measure_ne_top ν _)).comp
      (tendsto_measure_iUnion_atTop (μ := ν) (s := fun n => basicSet (partialSups b n)) fun _ _ h => basicSet_mono (mono h))
    have lim' := CompleteValuedLattice.tendsto_val_iSup (a := fun n => ι (partialSups b n)) fun _ _ h => OrderHomClass.mono ι (mono h)
    simp only [← hν, ← hc] at lim'
    refine ⟨c, (EventuallyEqSet.countable_iUnion hb).trans ?_⟩
    rw [union]
    refine ae_eq_of_subset_of_measure_ge (iUnion_subset fun n => basicSet_mono (le n)) ?_
      (MeasurableSet.iUnion fun n => measurableSet_basicSet _).nullMeasurableSet (measure_ne_top _ _)
    exact ((ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).1
      (tendsto_nhds_unique lim' lim)).le

omit hν in
theorem exists_cell_model_of_boolean_algebra (closed : ∀ b : ℕ → B, Monotone b → ∃ c, ι c = ⨆ n, ι (b n)) :
    ∃ C : MeasureLattice (StonePoint B) L, (∀ b, C.cell (basicSet b) = ι b) ∧ ∀ E, ∃ b, C.cell E = ι b := by
  obtain ⟨ν, _, hν⟩ := exists_measure_of_valuation ι
  have rep : ∀ E : Set (StonePoint B), ∃ b, MeasurableSet E → E =ᵐ[ν] basicSet b := fun E => by
    by_cases hE : MeasurableSet E
    · exact (ae_eq_basicSet inj hν closed hE).imp fun _ h _ => h
    · exact ⟨⊥, fun h => absurd h hE⟩
  choose r hr using rep
  have uniq : ∀ {E : Set (StonePoint B)} {b : B}, MeasurableSet E → E =ᵐ[ν] basicSet b → r E = b := fun hE h =>
    eq_of_basicSet_ae_eq inj hν ((hr _ hE).symm.trans h)
  refine ⟨⟨ν, inferInstance, fun E => ι (r E), ?_, fun E F hE hF => ?_, fun E F hE hF => ?_, fun E hE => ?_⟩,
    fun b => congrArg ι (uniq (measurableSet_basicSet b) .rfl), fun E => ⟨r E, rfl⟩⟩
  · exact (congrArg ι (uniq .univ basicSet_top.symm.eventuallyEq)).trans ι.map_top'
  · rw [uniq (hE.inter hF) (basicSet_inf (r E) (r F) ▸ (hr E hE).inter (hr F hF))]
    exact ι.map_inf' _ _
  · rw [uniq (hE.union hF) (basicSet_sup (r E) (r F) ▸ (hr E hE).union (hr F hF))]
    exact ι.map_sup' _ _
  · rw [← hν, measureReal_congr (hr E hE)]
end Cells

end LinearSystems.JointCells
end

-- Project 11 · P.M71133
section
open Filter Topology MeasureTheory
namespace LinearSystems.JointCells
variable {L : Type*} [CompleteValuedLattice L] {K : Sublattice L}

structure SplittingPair (K : Sublattice L) (e e' : L) : Prop where
  mem : e ∈ K
  mem' : e' ∈ K
  isCompl : IsCompl e e'
  cut : ∀ S ∈ K, S = S ⊓ e ⊔ S ⊓ e'

theorem split_iff_val_add {S e e' : L} (h : Disjoint e e') : S = S ⊓ e ⊔ S ⊓ e' ↔ val S = val (S ⊓ e) + val (S ⊓ e') := by
  have add := ValuedLattice.valuation_sup_add_inf (S ⊓ e) (S ⊓ e')
  rw [(h.mono inf_le_right inf_le_right).eq_bot, CompleteValuedLattice.val_bot, add_zero] at add
  rw [← add]
  exact ⟨congrArg val, fun e => (ValuedLattice.eq_of_le_of_val_le (sup_le inf_le_left inf_le_left) e.le).symm⟩

namespace SplittingPair
variable {e e' f f' : L}

theorem symm (h : SplittingPair K e e') : SplittingPair K e' e :=
  ⟨h.mem', h.mem, h.isCompl.symm, fun S hS => (h.cut S hS).trans (sup_comm _ _)⟩

theorem top (hb : ⊥ ∈ K) (ht : ⊤ ∈ K) : SplittingPair K ⊤ ⊥ := ⟨ht, hb, isCompl_top_bot, fun S _ => by simp⟩

theorem le_complement_of_disjoint (h : SplittingPair K e e') {S : L} (hS : S ∈ K) (d : Disjoint S e) : S ≤ e' := by
  rw [h.cut S hS, d.eq_bot, bot_sup_eq]
  exact inf_le_right

theorem complement_unique (h : SplittingPair K e e') (hf : f ∈ K) (c : IsCompl e f) : f = e' := by
  refine ValuedLattice.eq_of_le_of_val_le (h.le_complement_of_disjoint hf c.disjoint.symm) ?_
  have h₁ := ValuedLattice.valuation_sup_add_inf e f
  have h₂ := ValuedLattice.valuation_sup_add_inf e e'
  rw [c.sup_eq_top, c.inf_eq_bot] at h₁
  rw [h.isCompl.sup_eq_top, h.isCompl.inf_eq_bot] at h₂
  linarith

theorem complement_antitone (h : SplittingPair K e e') (g : SplittingPair K f f') (le : e ≤ f) : f' ≤ e' :=
  h.le_complement_of_disjoint g.mem' (g.isCompl.disjoint.symm.mono_right le)

theorem sup_inf_distrib (h : SplittingPair K e e') {S T : L} (hS : S ∈ K) (hT : T ∈ K) : (S ⊔ T) ⊓ e = S ⊓ e ⊔ T ⊓ e := by
  have split : S ⊔ T = (S ⊓ e ⊔ T ⊓ e) ⊔ (S ⊓ e' ⊔ T ⊓ e') := by
    rw [sup_sup_sup_comm, ← h.cut S hS, ← h.cut T hT]
  rw [split, sup_inf_assoc_of_le _ (sup_le inf_le_right inf_le_right),
    (h.isCompl.disjoint.symm.mono_left (sup_le inf_le_right inf_le_right)).eq_bot, sup_bot_eq]

theorem inf (h : SplittingPair K e e') (g : SplittingPair K f f') : SplittingPair K (e ⊓ f) (e' ⊔ f') := by
  have part : (e' ⊔ f') ⊓ e = f' ⊓ e := by
    rw [h.sup_inf_distrib h.mem' g.mem', h.isCompl.symm.inf_eq_bot, bot_sup_eq]
  have cut : ∀ S ∈ K, S = S ⊓ (e ⊓ f) ⊔ S ⊓ (e' ⊔ f') := fun S hS => by
    refine le_antisymm ?_ (sup_le inf_le_left inf_le_left)
    calc S = (S ⊓ e ⊓ f ⊔ S ⊓ e ⊓ f') ⊔ S ⊓ e' := by rw [← g.cut _ (K.inf_mem hS h.mem), ← h.cut S hS]
      _ ≤ _ := sup_le (sup_le_sup (inf_assoc ..).le (inf_le_inf inf_le_left le_sup_right))
        (le_sup_of_le_right (inf_le_inf_left S le_sup_left))
  refine ⟨K.inf_mem h.mem g.mem, K.sup_mem h.mem' g.mem', .of_eq ?_ ?_, cut⟩
  · rw [inf_comm, ← inf_assoc, part, inf_right_comm, g.isCompl.symm.inf_eq_bot, bot_inf_eq]
  · have top : ⊤ ∈ K := h.isCompl.sup_eq_top ▸ K.sup_mem h.mem h.mem'
    simpa only [top_inf_eq] using (cut ⊤ top).symm

theorem sup (h : SplittingPair K e e') (g : SplittingPair K f f') : SplittingPair K (e ⊔ f) (e' ⊓ f') := (h.symm.inf g.symm).symm

theorem iSup_of_monotone (closed : ValuedLattice.valClosure (K : Set L) ⊆ K) {e e' : ℕ → L} (h : ∀ n, SplittingPair K (e n) (e' n))
    (mono : Monotone e) : SplittingPair K (⨆ n, e n) (⨅ n, e' n) := by
  have anti : Antitone e' := fun m n l => (h m).complement_antitone (h n) (mono l)
  have compl : IsCompl (⨆ n, e n) (⨅ n, e' n) := by
    refine .of_eq ?_ ?_
    · rw [inf_comm, CompleteValuedLattice.inf_iSup_directed mono.directed_le, iSup_eq_bot]
      exact fun n => ((h n).isCompl.disjoint.symm.mono_left (iInf_le _ n)).eq_bot
    · rw [CompleteValuedLattice.sup_iInf_directed anti.directed_ge, iInf_eq_top]
      exact fun n => ((h n).isCompl.codisjoint.mono_left (le_iSup _ n)).eq_top
  refine ⟨closed fun ε hε => ?_, closed fun ε hε => ?_, compl, fun S hS => (split_iff_val_add compl.disjoint).2 ?_⟩
  · obtain ⟨n, hn⟩ := ((CompleteValuedLattice.tendsto_val_iSup mono).eventually_const_lt (sub_lt_self _ hε)).exists
    exact ⟨e n, (h n).mem, by rw [ValuedLattice.valDist_comm, ValuedLattice.valDist_of_le (le_iSup e n)]; linarith⟩
  · obtain ⟨n, hn⟩ := ((CompleteValuedLattice.tendsto_val_iInf anti).eventually_lt_const (lt_add_of_pos_right _ hε)).exists
    exact ⟨e' n, (h n).mem', by rw [ValuedLattice.valDist_of_le (iInf_le e' n)]; linarith⟩
  · have up := CompleteValuedLattice.tendsto_val_iSup (a := fun n => S ⊓ e n) fun _ _ l => inf_le_inf_left S (mono l)
    have down := CompleteValuedLattice.tendsto_val_iInf (a := fun n => S ⊓ e' n) fun _ _ l => inf_le_inf_left S (anti l)
    rw [CompleteValuedLattice.inf_iSup_directed mono.directed_le, inf_iInf]
    exact tendsto_nhds_unique (tendsto_const_nhds.congr fun n => (split_iff_val_add (h n).isCompl.disjoint).1
      ((h n).cut S hS)) (up.add down)
end SplittingPair

def splittingElements (K : Sublattice L) : Sublattice L where
  carrier := {e | ∃ e', SplittingPair K e e'}
  supClosed' := fun _ ⟨_, h⟩ _ ⟨_, g⟩ => ⟨_, h.sup g⟩
  infClosed' := fun _ ⟨_, h⟩ _ ⟨_, g⟩ => ⟨_, h.inf g⟩

theorem iInf_mem_of_antitone (closed : ValuedLattice.valClosure (K : Set L) ⊆ K) {e : ℕ → L} (h : ∀ n, e n ∈ splittingElements K)
    (anti : Antitone e) : ⨅ n, e n ∈ splittingElements K := by
  choose e' he using h
  exact ⟨_, (SplittingPair.iSup_of_monotone closed (fun n => (he n).symm) fun m n l => (he n).complement_antitone (he m) (anti l)).symm⟩

theorem exists_cell_model_of_closed_sublattice.{u} {L : Type u} [CompleteValuedLattice L] {K : Sublattice L} (hb : ⊥ ∈ K) (ht : ⊤ ∈ K)
    (closed : ValuedLattice.valClosure (K : Set L) ⊆ K) : ∃ (Ω : Type u) (_ : MeasurableSpace Ω) (C : MeasureLattice Ω L),
      (∀ e ∈ splittingElements K, ∃ E, MeasurableSet E ∧ C.cell E = e) ∧ ∀ S ∈ K, C.RespectsCells S := by
  let _ : BoundedOrder (splittingElements K) := Subtype.boundedOrder ⟨_, (SplittingPair.top hb ht).symm⟩ ⟨_, SplittingPair.top hb ht⟩
  let _ : DistribLattice (splittingElements K) := .ofInfSupLe fun a b c => by
    obtain ⟨_, ha⟩ := a.2
    obtain ⟨_, hb⟩ := b.2
    obtain ⟨_, hc⟩ := c.2
    change a.1 ⊓ (b.1 ⊔ c.1) ≤ a.1 ⊓ b.1 ⊔ a.1 ⊓ c.1
    rw [inf_comm, ha.sup_inf_distrib hb.mem hc.mem, inf_comm a.1, inf_comm a.1]
  have : ComplementedLattice (splittingElements K) := ⟨fun ⟨e, e', h⟩ => ⟨⟨e', e, h.symm⟩,
    .of_eq (Subtype.ext h.isCompl.inf_eq_bot) (Subtype.ext h.isCompl.sup_eq_top)⟩⟩
  let _ := DistribLattice.booleanAlgebraOfComplemented (splittingElements K)
  let ι : BoundedLatticeHom (splittingElements K) L := ⟨⟨⟨Subtype.val, fun _ _ => rfl⟩, fun _ _ => rfl⟩, rfl, rfl⟩
  obtain ⟨C, basic_eq, range⟩ := exists_cell_model_of_boolean_algebra (ι := ι) Subtype.val_injective fun b mono => by
    choose e' he using fun n => (b n).2
    exact ⟨⟨_, _, SplittingPair.iSup_of_monotone closed he mono⟩, rfl⟩
  refine ⟨_, _, C, fun e he => ⟨_, measurableSet_basicSet (⟨e, he⟩ : splittingElements K), basic_eq _⟩, fun S hS E hE => ?_⟩
  obtain ⟨⟨e, e', he⟩, h₁⟩ := range E
  obtain ⟨⟨f, f', hf⟩, h₂⟩ := range Eᶜ
  have compl := C.cell_isCompl hE
  rw [h₁, h₂] at compl ⊢
  exact he.complement_unique hf.mem compl ▸ he.cut S hS

end LinearSystems.JointCells
end

-- Project 11 · P.M86611
section
open Filter Topology MeasureTheory Set
namespace LinearSystems.JointCells
variable {L : Type*} [CompleteValuedLattice L]

theorem iInf_step_of_tendsto_lt (x : LatticeFiltration L) {u : ℕ → ℝ} {a : ℝ} (lt : ∀ n, u n < a) (lim : Tendsto u atTop (𝓝 a)) :
    ⨅ n, x.step (u n) = x.step a := by
  refine le_antisymm (x.left a ▸ le_iInf₂ fun b hb => ?_) (le_iInf fun n => x.anti (lt n).le)
  obtain ⟨n, hn⟩ := (lim.eventually_const_lt hb).exists
  exact iInf_le_of_le n (x.anti hn.le)

theorem iSup_step_of_tendsto_gt (x : LatticeFiltration L) {u : ℕ → ℝ} {a : ℝ} (lt : ∀ n, a < u n) (lim : Tendsto u atTop (𝓝 a)) :
    ⨆ n, x.step (u n) = ⨆ b ∈ Ioi a, x.step b := by
  refine le_antisymm (iSup_le fun n => le_iSup₂_of_le (u n) (lt n) le_rfl) (iSup₂_le fun b hb => ?_)
  obtain ⟨n, hn⟩ := (lim.eventually_lt_const hb).exists
  exact le_iSup_of_le n (x.anti hn.le)

theorem iInf_step_rat (x : LatticeFiltration L) (a : ℝ) : ⨅ q : {q : ℚ // (q : ℝ) < a}, x.step q.1 = x.step a := by
  refine le_antisymm (x.left a ▸ le_iInf₂ fun b hb => ?_) (le_iInf fun q => x.anti q.2.le)
  obtain ⟨q, h₁, h₂⟩ := exists_rat_btwn (show b < a from hb)
  exact iInf_le_of_le ⟨q, h₂⟩ (x.anti h₁.le)

theorem iInf_step_nat (x : LatticeFiltration L) : ⨅ n : ℕ, x.step n = ⊥ := by
  refine le_bot_iff.1 (x.bot ▸ le_iInf fun a => ?_)
  obtain ⟨n, hn⟩ := exists_nat_ge a
  exact iInf_le_of_le n (x.anti hn)

theorem iSup_step_neg_nat (x : LatticeFiltration L) : ⨆ n : ℕ, x.step (-n) = ⊤ := by
  refine top_le_iff.1 (x.top ▸ iSup_le fun a => ?_)
  obtain ⟨n, hn⟩ := exists_nat_ge (-a)
  exact le_iSup_of_le n (x.anti (neg_le.1 hn))

theorem step_mem_splittingElements {K : Sublattice L} (closed : ValuedLattice.valClosure (K : Set L) ⊆ K) {x x' : LatticeFiltration L} (h : LatticeFiltration.IsOpposite x x')
    (hx : ∀ a, x.step a ∈ K) (hx' : ∀ a, x'.step a ∈ K) (cancels_on_steps : ∀ S ∈ K, LatticeFiltration.CancelsOnIndicator x x' S) (a : ℝ) :
    x.step a ∈ splittingElements K := by
  have dense : Dense {t | 0 < x.distribution {b | id b = t}}ᶜ :=
    (Measure.countable_meas_level_set_pos measurable_id).dense_compl ℝ
  obtain ⟨u, mono, mem, lim⟩ := dense.exists_seq_strictMono_tendsto a
  rw [← iInf_step_of_tendsto_lt x (fun n => (mem n).1) lim]
  refine iInf_mem_of_antitone closed (fun n => ?_) fun _ _ l => x.anti (mono.monotone l)
  have null : x.distribution {u n} = 0 := by simpa using (mem n).2
  exact ⟨_, hx _, hx' _, h.isCompl_of_no_atom null, fun S hS => (h.cancelsOnIndicator_iff_split S).1 (cancels_on_steps S hS) _ null⟩

section Cells
variable {Ω : Type*} [MeasurableSpace Ω] (C : MeasureLattice Ω L)

theorem cell_iInter_countable {ι : Type*} [Countable ι] [Nonempty ι] {E : ι → Set Ω}
    (hE : ∀ i, MeasurableSet (E i)) : C.cell (⋂ i, E i) = ⨅ i, C.cell (E i) := by
  obtain ⟨e, he⟩ := exists_surjective_nat ι
  rw [← he.iInter_comp, C.cell_iInter fun n => hE _, ← he.iInf_comp]

theorem measure_zero_of_cell_bot {E : Set Ω} (hE : MeasurableSet E) (h : C.cell E = ⊥) : C.ν E = 0 :=
  (measureReal_eq_zero_iff).1 (by rw [← C.valCell E hE, h, CompleteValuedLattice.val_bot])

theorem cell_eq_of_isCompl {E F : Set Ω} (hE : MeasurableSet E) (hF : MeasurableSet F)
    (h : IsCompl (C.cell E) (C.cell F)) : C.cell F = C.cell Eᶜ := by
  have h₁ : C.ν (E ∩ F) = 0 := measure_zero_of_cell_bot C (hE.inter hF) (by rw [C.cellInter E F hE hF, h.inf_eq_bot])
  have h₂ : C.ν (E ∪ F)ᶜ = 0 := measure_zero_of_cell_bot C (hE.union hF).compl (by
    have c := C.cell_isCompl (hE.union hF)
    rw [C.cellUnion E F hE hF, h.sup_eq_top] at c
    exact eq_bot_of_top_isCompl c)
  refine (C.cell_mono_ae hF hE.compl ?_).antisymm (C.cell_mono_ae hE.compl hF ?_)
  · filter_upwards [measure_eq_zero_iff_ae_notMem.1 h₁] with ω hω hF hE using hω ⟨hE, hF⟩
  · filter_upwards [measure_eq_zero_iff_ae_notMem.1 h₂] with ω hω hE using (not_not.1 hω).resolve_left hE

theorem exists_ereal_rep (x : LatticeFiltration L) (hx : ∀ a, ∃ E, MeasurableSet E ∧ C.cell E = x.step a) :
    ∃ g : Ω → EReal, Measurable g ∧ ∀ a : ℝ, C.cell {ω | a ≤ g ω} = x.step a := by
  classical
  choose E hMeasurable cell using hx
  refine ⟨fun ω => ⨅ q : ℚ, if ω ∈ E q then ⊤ else ((q : ℝ) : EReal),
    .iInf fun q => .ite (hMeasurable q) measurable_const measurable_const, fun a => ?_⟩
  have : Nonempty {q : ℚ // (q : ℝ) < a} := (exists_rat_lt a).elim fun q hq => ⟨⟨q, hq⟩⟩
  rw [← iInf_step_rat]
  simp only [← cell]
  rw [← cell_iInter_countable C fun q : {q : ℚ // (q : ℝ) < a} => hMeasurable q.1]
  congr 1
  ext ω
  simp only [mem_ofPred_eq, le_iInf_iff, mem_iInter, Subtype.forall]
  refine forall_congr' fun q => ?_
  by_cases hq : ω ∈ E q <;> simp [hq]

theorem exists_real_rep (x : LatticeFiltration L) (hx : ∀ a, ∃ E, MeasurableSet E ∧ C.cell E = x.step a) :
    ∃ f : Ω → ℝ, Measurable f ∧ ∀ a, C.cell {ω | a ≤ f ω} = x.step a := by
  obtain ⟨g, hMeasurable, cell⟩ := exists_ereal_rep C x hx
  have hMeasLevel : ∀ a : ℝ, MeasurableSet {ω | a ≤ g ω} := fun a => measurableSet_le measurable_const hMeasurable
  have high : C.ν (⋂ n : ℕ, {ω | ((n : ℝ) : EReal) ≤ g ω}) = 0 :=
    measure_zero_of_cell_bot C (.iInter fun n => hMeasLevel n) (by
      simp only [C.cell_iInter fun n : ℕ => hMeasLevel n, cell, iInf_step_nat])
  have low : C.ν (⋃ n : ℕ, {ω | ((-n : ℝ) : EReal) ≤ g ω})ᶜ = 0 :=
    measure_zero_of_cell_bot C (MeasurableSet.iUnion fun n : ℕ => hMeasLevel (-n)).compl (by
      have c := C.cell_isCompl (MeasurableSet.iUnion fun n : ℕ => hMeasLevel (-n))
      simp only [C.cell_iUnion fun n : ℕ => hMeasLevel (-n), cell, iSup_step_neg_nat] at c
      exact eq_bot_of_top_isCompl c)
  have real : ∀ᵐ ω ∂C.ν, ((g ω).toReal : EReal) = g ω := by
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 high, measure_eq_zero_iff_ae_notMem.1 low] with ω h₁ h₂
    refine EReal.coe_toReal (fun e => h₁ (mem_iInter.2 fun n => le_top.trans e.ge)) fun e => ?_
    obtain ⟨n, hn⟩ := mem_iUnion.1 (not_not.1 h₂)
    exact EReal.coe_ne_bot _ (le_bot_iff.1 (hn.trans e.le))
  refine ⟨fun ω => (g ω).toReal, hMeasurable.ereal_toReal, fun a => ?_⟩
  have hMeasReal : MeasurableSet {ω | a ≤ (g ω).toReal} := measurableSet_le measurable_const hMeasurable.ereal_toReal
  rw [← cell]
  refine (C.cell_mono_ae hMeasReal (hMeasLevel a) ?_).antisymm (C.cell_mono_ae (hMeasLevel a) hMeasReal ?_)
  · filter_upwards [real] with ω hω h using (EReal.coe_le_coe_iff.2 h).trans hω.le
  · filter_upwards [real] with ω hω h using EReal.coe_le_coe_iff.1 (le_trans h hω.ge)

theorem cell_neg_eq_opposite_step {x x' : LatticeFiltration L} (h : LatticeFiltration.IsOpposite x x') (hx' : ∀ a, ∃ E, MeasurableSet E ∧ C.cell E = x'.step a)
    {f : Ω → ℝ} (hMeasurable : Measurable f) (cell : ∀ a, C.cell {ω | a ≤ f ω} = x.step a) (a : ℝ) :
    C.cell {ω | a ≤ -f ω} = x'.step a := by
  obtain ⟨E, hE, e⟩ := hx' a
  obtain ⟨u, -, lt, lim⟩ := exists_seq_strictAnti_tendsto (-a)
  have hMeasLevel : ∀ n, MeasurableSet {ω | u n ≤ f ω} := fun n => measurableSet_le measurable_const hMeasurable
  have compl := (h.symm.isCompl_iSup a).symm
  rw [← iSup_step_of_tendsto_gt x lt lim, ← e] at compl
  simp only [← cell] at compl
  rw [← C.cell_iUnion hMeasLevel] at compl
  rw [← e, cell_eq_of_isCompl C (.iUnion hMeasLevel) hE compl]
  congr 1
  ext ω
  simp only [mem_ofPred_eq, mem_compl_iff, mem_iUnion, not_exists, not_le, le_neg]
  exact ⟨fun l n => l.trans_lt (lt n), fun l => ge_of_tendsto' lim fun n => (l n).le⟩
end Cells

theorem exists_joint_cells {J : Type} {x x' : J → LatticeFiltration L} (h : LatticeFiltration.OrthogonalPairs x x') :
    ∃ C : MeasureLattice (J → ℝ) L, (∀ j a, C.cell {p | a ≤ p j} = (x j).step a ∧ C.cell {p | a ≤ -p j} = (x' j).step a) ∧
      ∀ S, (∀ j, LatticeFiltration.CancelsOnIndicator (x j) (x' j) S) → C.RespectsCells S := by
  have hClosed := fun j => (h.opposite j).cancelsOnIndicator_closed
  let K : Sublattice L :=
    { carrier := {S | ∀ j, LatticeFiltration.CancelsOnIndicator (x j) (x' j) S}
      supClosed' := fun _ hS _ hT j => (hClosed j).2.2.1 (hS j) (hT j)
      infClosed' := fun _ hS _ hT j => (hClosed j).2.2.2.1 (hS j) (hT j) }
  have closed : ValuedLattice.valClosure (K : Set L) ⊆ K := fun S hS j =>
    (hClosed j).2.2.2.2 fun ε hε => (hS ε hε).imp fun _ hT => ⟨hT.1 j, hT.2⟩
  have mem : ∀ j a, (x j).step a ∈ K := fun j a i => (h.cancels_on_steps i j).1 a
  have mem' : ∀ j a, (x' j).step a ∈ K := fun j a i => (h.cancels_on_steps i j).2 a
  obtain ⟨Ω, _, C, cells, cut⟩ := exists_cell_model_of_closed_sublattice (K := K) (fun j => (hClosed j).1) (fun j => (hClosed j).2.1) closed
  have step := fun j a => cells _ (step_mem_splittingElements closed (h.opposite j) (mem j) (mem' j) (fun _ hS => hS j) a)
  have negativeStep := fun j a =>
    cells _ (step_mem_splittingElements closed (h.opposite j).symm (mem' j) (mem j) (fun _ hS => (hS j).symm) a)
  choose f hMeasurable cell using fun j => exists_real_rep C (x j) (step j)
  exact ⟨C.pushforward (fun ω j => f j ω) (Measurable.of_eval hMeasurable),
    fun j a => ⟨cell j a, cell_neg_eq_opposite_step C (h.opposite j) (negativeStep j) (hMeasurable j) (cell j) a⟩,
    fun S hS E hE => cut S hS _ (Measurable.of_eval hMeasurable hE)⟩

end LinearSystems.JointCells
end

-- Project 11 · P.M64333
section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
namespace LinearSystems.CellConstruction
variable {Ω : Type*} [MeasurableSpace Ω] {L : Type*} [CompleteValuedLattice L]

theorem memLp_of_cell_eq_step (C : MeasureLattice Ω L) {g : Ω → ℝ} (hg : Measurable g) {x : LatticeFiltration L}
    (h : ∀ a, C.cell {ω | a ≤ g ω} = x.step a) : MemLp g 2 C.ν := by
  have law : x.distribution = C.ν.map g := LatticeFiltration.distribution_eq_of_tail x fun a => by
    rw [map_measureReal_apply hg measurableSet_Ici, ← h]
    exact (C.valCell _ (hg measurableSet_Ici)).symm
  exact (law ▸ LatticeFiltration.memLp_two_id x : MemLp (fun a : ℝ => a) 2 (C.ν.map g)).comp_of_map hg.aemeasurable

theorem exists_Lp_of_cell_eq_steps (C : MeasureLattice Ω L) {g : Ω → ℝ} (hg : Measurable g) {x x' : LatticeFiltration L}
    (h : ∀ a, C.cell {ω | a ≤ g ω} = x.step a ∧ C.cell {ω | a ≤ -g ω} = x'.step a) :
    ∃ f : Lp ℝ 2 C.ν, f =ᵐ[C.ν] g ∧ C.levelFiltration f = x ∧ C.levelFiltration (-f) = x' := by
  have mem := memLp_of_cell_eq_step C hg fun a => (h a).1
  refine ⟨mem.toLp g, mem.coeFn_toLp, LatticeFiltration.ext (funext fun a => ?_), LatticeFiltration.ext (funext fun a => ?_)⟩
  · exact (C.step_levelFiltration _ hg mem.coeFn_toLp a).trans (h a).1
  · exact (C.step_levelFiltration _ hg.neg ((Lp.coeFn_neg _).trans mem.coeFn_toLp.neg) a).trans (h a).2

end LinearSystems.CellConstruction
end

-- Project 11 · P.M56375
section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
namespace LinearSystems
universe u

namespace LatticeFiltration
variable {L : Type*} [CompleteValuedLattice L]
open MetricCone
theorem OrthogonalPairs.exists_joint_cells {J : Type} [Countable J] {x x' : J → LatticeFiltration L} (h : OrthogonalPairs x x') :
    ∃ C : MeasureLattice (J → ℝ) L, (∀ j a, C.cell {p | a ≤ p j} = (x j).step a ∧ C.cell {p | a ≤ -p j} = (x' j).step a) ∧
      ∀ S, (∀ j, CancelsOnIndicator (x j) (x' j) S) → C.RespectsCells S := JointCells.exists_joint_cells h
theorem OrthogonalPairs.exists_Lp_isometry {J : Type} [Fintype J] {x x' : J → LatticeFiltration L} (h : OrthogonalPairs x x') :
    ∃ (ν : Measure (J → ℝ)) (_ : IsFiniteMeasure ν) (levelFiltration : Lp ℝ 2 ν → LatticeFiltration L), Isometry levelFiltration ∧
      (∀ f g, levelFiltration (f + g) = levelFiltration f ⊞₂ levelFiltration g) ∧ (∀ (c : ℝ≥0) f, levelFiltration ((c : ℝ) • f) = c • levelFiltration f) ∧
      (∀ j, ∃ f : Lp ℝ 2 ν, (f =ᵐ[ν] fun p => p j) ∧ levelFiltration f = x j ∧ levelFiltration (-f) = x' j) ∧
      (∀ f, (levelFiltration f).distribution = ν.map f) ∧
      ∀ S, (∀ j, CancelsOnIndicator (x j) (x' j) S) → ∀ f, CancelsOnIndicator (levelFiltration f) (levelFiltration (-f)) S := by
  obtain ⟨C, coord, hSplit⟩ := OrthogonalPairs.exists_joint_cells h
  exact ⟨C.ν, C.fin, C.levelFiltration, C.isometry_levelFiltration, C.levelFiltration_add, C.levelFiltration_smul,
    fun j => CellConstruction.exists_Lp_of_cell_eq_steps C (measurable_pi_apply j) (coord j), C.distribution_levelFiltration,
    fun S hS => (C.respectsCells_iff_cancels S).1 (hSplit S hS)⟩
theorem exists_coordinate_Lp {J : Type} {x x' : J → LatticeFiltration L} (C : MeasureLattice (J → ℝ) L)
    (h : ∀ j a, C.cell {p | a ≤ p j} = (x j).step a ∧ C.cell {p | a ≤ -p j} = (x' j).step a) (j : J) :
    ∃ f : Lp ℝ 2 C.ν, (f =ᵐ[C.ν] fun p => p j) ∧ C.levelFiltration f = x j ∧ C.levelFiltration (-f) = x' j :=
  CellConstruction.exists_Lp_of_cell_eq_steps C (measurable_pi_apply j) (h j)
end LatticeFiltration

end LinearSystems
end

end RationalAbcReading.LocalGeometry
end
