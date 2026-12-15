import RationalAbc.LocalEstimate.GridActionModel
import Mathlib.MeasureTheory.Function.Floor

/-!
# From floor cells to a finite grid of projections

Project 11, P.M17319 through line 341, using the setup in TraceModel.
Reading of Alpöge–Anonymous–Claude.

Trace every cell projection into the subquotient. Only its intersection
with the truncated strip matters. The possible integer labels on that
strip fit in a finite box, so the projections sum to one and split the
quotient into finitely many blocks.

Trace the polynomial expansions block by block for both the action and
its inverse. Rounding a shifted inequality costs one more grid step.
The resulting CellGrid therefore has defect parameter c + 1.
-/

noncomputable section

namespace RationalAbcReading.LocalGeometry

open LinearSystems.Coordinates.GaussianGrid LinearSystems.Coordinates.WittCoordinates

open LinearSystems.Coordinates (LatticeExpression)

-- Project 11 · P.M17319 · lines 11–20, 32–341, 529
section
open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
namespace LinearSystems.Coordinates.GaussianGrid
open ValuedSpace SubmoduleModel

variable {B : Type} [Fintype B] [DecidableEq B] {p : ℕ} [Fact p.Prime] {j : B → ℕ} {Ω : ValuedSpace.{0} (PrimeFieldClosure p)} {κ : ℝ}

namespace GaussianModel
variable (X : GaussianModel p Ω j κ)
private theorem cell_mono {E F : Set (PairSample B)} (hE : MeasurableSet E) (hF : MeasurableSet F) (h : E ⊆ F) :
    X.C.cell E ≤ X.C.cell F := X.C.cell_mono_ae hE hF h.eventuallyLE

private theorem cell_projection {E F : Set (PairSample B)} (hE : MeasurableSet E) (hF : MeasurableSet F) :
    (X.C.cell F).mapEnd (X.e E) = X.C.cell (E ∩ F) := by
  rw [← X.cell_action.2.2.2.1 F hF, ← Sub.mapEnd_mul, ← X.cell_action.2.1 E F hE hF, X.cell_action.2.2.2.1 _ (hE.inter hF)]

private def Stab (f : Ω.toSubmoduleModel.endomorphismAlgebra) (E : Set (PairSample B)) : Prop :=
  MeasurableSet E ∧ (X.C.cell E).mapEnd f ≤ X.C.cell E

variable {X} in
private theorem Stab.inter {f : Ω.toSubmoduleModel.endomorphismAlgebra} {E F : Set (PairSample B)} (hE : X.Stab f E) (hF : X.Stab f F) :
    X.Stab f (E ∩ F) := by
  refine ⟨hE.1.inter hF.1, ?_⟩
  rw [X.C.cellInter E F hE.1 hF.1]
  exact le_inf ((Endomorphisms.mapEnd_mono f inf_le_left).trans hE.2) ((Endomorphisms.mapEnd_mono f inf_le_right).trans hF.2)

variable {X} in
private theorem Stab.union {f : Ω.toSubmoduleModel.endomorphismAlgebra} {E F : Set (PairSample B)} (hE : X.Stab f E) (hF : X.Stab f F) :
    X.Stab f (E ∪ F) := by
  refine ⟨hE.1.union hF.1, ?_⟩
  rw [X.C.cellUnion E F hE.1 hF.1]
  exact (Sub.gc_mapEnd_comapEnd f).l_sup.trans_le (sup_le_sup hE.2 hF.2)

private theorem stable_iInter {f : Ω.toSubmoduleModel.endomorphismAlgebra} {E : B → Set (PairSample B)} (hE : ∀ β, X.Stab f (E β)) (s : Finset B) :
    X.Stab f (⋂ β ∈ s, E β) := by
  induction s using Finset.induction_on with
  | empty => simpa using ⟨MeasurableSet.univ, le_top.trans X.C.cellUniv.ge⟩
  | insert β s _ ih => simpa only [Finset.set_biInter_insert] using (hE β).inter ih

private theorem stable_iUnion {f : Ω.toSubmoduleModel.endomorphismAlgebra} {E : B → Set (PairSample B)} (hE : ∀ β, X.Stab f (E β)) (s : Finset B) :
    X.Stab f (⋃ β ∈ s, E β) := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.notMem_empty, Set.iUnion_of_empty, Set.iUnion_empty]
    exact ⟨MeasurableSet.empty, by rw [X.C.cell_empty]; exact (Sub.gc_mapEnd_comapEnd f).l_bot.le⟩
  | insert β s _ ih => simpa only [Finset.set_biUnion_insert] using (hE β).union ih

private theorem stable_of_commute {f : Ω.toSubmoduleModel.endomorphismAlgebra} {E : Set (PairSample B)} (hE : MeasurableSet E)
    (h : Commute f (X.e E)) : X.Stab f E := by
  refine ⟨hE, ?_⟩
  rw [← X.cell_action.2.2.2.1 E hE, ← Sub.mapEnd_mul, h.eq]
  exact Endomorphisms.mapEnd_top_mul_le _ _

omit [Fintype B] [DecidableEq B] in
private theorem measurable_first (β : B) : Measurable fun ω : PairSample B => (ω β).1 := (measurable_pi_apply β).fst
omit [Fintype B] [DecidableEq B] in
private theorem measurable_second (β : B) : Measurable fun ω : PairSample B => (ω β).2 := (measurable_pi_apply β).snd

private theorem stabilizes_pair (P : BoxParameters) {f : Ω.toSubmoduleModel.endomorphismAlgebra}
    (hCommutes : ∀ F : Set (B → ℝ), MeasurableSet F → Commute f (X.e (pairSum ⁻¹' F)))
    (hx : ∀ β (a : ℝ), (X.C.cell {ω | a ≤ (ω β).2}).mapEnd f ≤ X.C.cell {ω | a ≤ (ω β).2}) :
    f ∈ stabilizerPair (X.liftBase P) (X.M P) := by
  have hSumStable : ∀ β (a : ℝ), X.Stab f {ω | a ≤ pairSum ω β} := fun β a =>
    have hF : MeasurableSet {v : B → ℝ | a ≤ v β} := measurableSet_le measurable_const (measurable_pi_apply β)
    X.stable_of_commute (measurable_pairSum hF) (hCommutes _ hF)
  have hSecondStable : ∀ β (a : ℝ), X.Stab f {ω | a ≤ (ω β).2} := fun β a =>
    ⟨measurableSet_le measurable_const (measurable_second β), hx β a⟩
  have hM : X.Stab f P.outerRegion := by
    convert X.stable_iInter (fun β => (hSumStable β P.A).inter (hSecondStable β 0)) Finset.univ using 1
    ext ω
    simp [BoxParameters.outerRegion]
  have hK : X.Stab f (P.outerRegion \ P.truncatedStrip) := by
    convert hM.inter (X.stable_iUnion (fun β => (hSumStable β (P.A + P.Δ)).union (hSecondStable β P.R)) Finset.univ) using 1
    ext ω
    simp only [BoxParameters.outerRegion, BoxParameters.truncatedStrip, BoxParameters.uncutStrip, Set.mem_sdiff, Set.mem_inter_iff, Set.mem_ofPred_eq, Finset.mem_univ,
      Set.iUnion_true, Set.mem_iUnion, Set.mem_union]
    refine and_congr_right fun h => ⟨fun h' => ?_, fun ⟨β, hβ⟩ h' => ?_⟩
    · by_contra ne
      simp only [not_exists, not_or, not_le] at ne
      exact h' ⟨fun β => ⟨(h β).1, (ne β).1⟩, fun β => ⟨(h β).2, (ne β).2⟩⟩
    · exact hβ.elim (h'.1 β).2.not_ge (h'.2 β).2.not_ge
  exact ⟨hM.2, hK.2⟩

private theorem projection_stabilizes_pair (P : BoxParameters) {E : Set (PairSample B)} (hE : MeasurableSet E) : X.e E ∈ stabilizerPair (X.liftBase P) (X.M P) :=
  ⟨(X.cell_action.2.2.2.2 _).1 (X.C.cell_isCellSplit P.measurable_outerRegion) E hE,
    (X.cell_action.2.2.2.2 _).1 (X.C.cell_isCellSplit (P.measurable_outerRegion.diff P.measurable_truncatedStrip)) E hE⟩

theorem traceCell_mono_on_strip (P : BoxParameters) {E F : Set (PairSample B)} (hE : MeasurableSet E) (hF : MeasurableSet F)
    (h : E ∩ P.truncatedStrip ⊆ F) : X.traceCell P (X.C.cell E) ≤ X.traceCell P (X.C.cell F) := by
  have hM : MeasurableSet (P.outerRegion : Set (PairSample B)) := P.measurable_outerRegion
  have hK := hM.diff P.measurable_truncatedStrip
  rw [InducedOperators.trace_le_iff, M, liftBase, ← X.C.cellInter _ _ hE hM, ← X.C.cellInter _ _ hF hM,
    ← X.C.cellUnion _ _ (hF.inter hM) hK]
  refine X.cell_mono (hE.inter hM) ((hF.inter hM).union hK) fun ω hω => ?_
  by_cases hR : ω ∈ P.truncatedStrip
  exacts [Or.inl ⟨h ⟨hω.1, hR⟩, hω.2⟩, Or.inr ⟨hω.2, hR⟩]

private def tracedCellProjection (P : BoxParameters) (E : Set (PairSample B)) : (X.traceSpace P).toSubmoduleModel.endomorphismAlgebra := InducedOperators.inducedOperator (X.liftBase_le_ceiling P) (X.e E)

private theorem tracedCellProjection_image (P : BoxParameters) {E : Set (PairSample B)} (hE : MeasurableSet E) :
    Sub.mapEnd (X.tracedCellProjection P E) ⊤ = X.traceCell P (X.C.cell E) := by
  have hM : MeasurableSet (P.outerRegion : Set (PairSample B)) := P.measurable_outerRegion
  have cut : (X.M P).mapEnd (X.e E) = X.C.cell (E ∩ P.outerRegion) := X.cell_projection hE hM
  rw [← InducedOperators.trace_ceiling (X.liftBase_le_ceiling P), tracedCellProjection, InducedOperators.image_traceTo (X.projection_stabilizes_pair P hE) le_rfl, cut]
  exact le_antisymm (X.traceCell_mono_on_strip P (hE.inter hM) hE fun ω hω => hω.1.1)
    (X.traceCell_mono_on_strip P hE (hE.inter hM) fun ω hω => ⟨hω.1, fun β => ⟨(hω.2.1 β).1, (hω.2.2 β).1⟩⟩)

private theorem traceProjection_zero (P : BoxParameters) {E : Set (PairSample B)} (hE : MeasurableSet E) (h : E ∩ P.truncatedStrip ⊆ ∅) : X.tracedCellProjection P E = 0 := by
  rw [← Endomorphisms.image_top_eq_bot_iff, X.tracedCellProjection_image P hE, ← le_bot_iff, ← traceTo_bot (X.liftBase_le_ceiling P) Unit, ← X.C.cell_empty]
  exact X.traceCell_mono_on_strip P hE .empty h

private theorem traceProjection_inter (P : BoxParameters) {E F : Set (PairSample B)} (hE : MeasurableSet E) (hF : MeasurableSet F) :
    X.tracedCellProjection P (E ∩ F) = X.tracedCellProjection P E * X.tracedCellProjection P F := by
  rw [tracedCellProjection, X.cell_action.2.1 E F hE hF, InducedOperators.inducedOperator_mul (X.projection_stabilizes_pair P hE) (X.projection_stabilizes_pair P hF), tracedCellProjection, tracedCellProjection]

private theorem traceProjection_union (P : BoxParameters) {E F : Set (PairSample B)} (hE : MeasurableSet E) (hF : MeasurableSet F)
    (h : Disjoint E F) : X.tracedCellProjection P (E ∪ F) = X.tracedCellProjection P E + X.tracedCellProjection P F := by
  rw [tracedCellProjection, X.cell_action.2.2.1 E F hE hF h, InducedOperators.inducedOperator_add (X.projection_stabilizes_pair P hE) (X.projection_stabilizes_pair P hF), tracedCellProjection, tracedCellProjection]

private theorem traceProjection_congr (P : BoxParameters) {E F : Set (PairSample B)} (hE : MeasurableSet E) (hF : MeasurableSet F)
    (h : E ∩ P.truncatedStrip = F ∩ P.truncatedStrip) : X.tracedCellProjection P E = X.tracedCellProjection P F := by
  have hR : MeasurableSet (P.truncatedStrip : Set (PairSample B)) := P.measurable_truncatedStrip
  have cut : ∀ E, MeasurableSet E → X.tracedCellProjection P E = X.tracedCellProjection P (E ∩ P.truncatedStrip) := fun E hE => by
    conv_lhs => rw [← Set.inter_union_sdiff E P.truncatedStrip]
    rw [X.traceProjection_union P (hE.inter hR) (hE.diff hR) (Set.disjoint_sdiff_right.mono_left Set.inter_subset_right),
      X.traceProjection_zero P (hE.diff hR) fun ω hω => hω.1.2 hω.2, add_zero]
  rw [cut E hE, cut F hF, h]

variable (p) in
def region (P : BoxParameters) (D : ℕ) (H : Set (B → ℕ)) : Set (PairSample B) := {ω | ∃ h ∈ H, ∀ β, gridIndex (p := p) P D ω β = h β}

omit [DecidableEq B] [Fact p.Prime] in
private theorem measurable_floorCell (D : ℕ) (k : B → ℤ) : MeasurableSet (floorCell (p := p) D k) := by
  have m : Measurable fun (ω : PairSample B) β => ⌊(ω β).1 * (p : ℝ) ^ D⌋ :=
    Measurable.of_eval fun β => ((measurable_first β).mul_const _).floor
  exact m (MeasurableSet.of_discrete (s := {k' | ∀ β, k' β = k β}))

omit [DecidableEq B] [Fact p.Prime] in
theorem measurable_region (P : BoxParameters) (D : ℕ) (H : Set (B → ℕ)) : MeasurableSet (region p P D H) := by
  have m : Measurable (gridIndex (p := p) P D : PairSample B → B → ℤ) :=
    Measurable.of_eval fun β => ((measurable_first β).mul_const _).floor.const_sub _
  exact m (MeasurableSet.of_discrete (s := {k | ∃ h ∈ H, ∀ β, k β = (h β : ℤ)}))

variable (p) in
private def floorLabel (P : BoxParameters) (D : ℕ) (h : B → ℕ) : B → ℤ := fun β => ⌊(P.A + P.Δ) * (p : ℝ) ^ D⌋ - h β

omit [Fintype B] [DecidableEq B] [Fact p.Prime] in
private theorem region_singleton (P : BoxParameters) (D : ℕ) (h : B → ℕ) : region p P D {h} = floorCell (p := p) D (floorLabel p P D h) := by
  ext ω
  simp only [region, floorCell, floorLabel, gridIndex, Set.mem_singleton_iff, exists_eq_left, Set.mem_ofPred_eq]
  exact forall_congr' fun β => by omega

omit [Fintype B] [DecidableEq B] [Fact p.Prime] in
private theorem region_union (P : BoxParameters) (D : ℕ) (H H' : Set (B → ℕ)) :
    region p P D (H ∪ H') = region p P D H ∪ region p P D H' := by
  ext ω
  simp only [region, Set.mem_union, Set.mem_ofPred_eq, or_and_right, exists_or]

omit [Fintype B] [DecidableEq B] [Fact p.Prime] in
private theorem disjoint_regions (P : BoxParameters) (D : ℕ) {H H' : Set (B → ℕ)} (h : Disjoint H H') :
    Disjoint (region p P D H) (region p P D H') := by
  rw [Set.disjoint_left]
  rintro ω ⟨a, ha, haIndex⟩ ⟨b, hb, hbIndex⟩
  obtain rfl : a = b := funext fun β => Nat.cast_injective (R := ℤ) ((haIndex β).symm.trans (hbIndex β))
  exact Set.disjoint_left.1 h ha hb

variable (p B) in
def box (P : BoxParameters) (D : ℕ) : Finset (B → ℕ) := Fintype.piFinset fun _ =>
  Finset.range ((⌊(P.A + P.Δ) * (p : ℝ) ^ D⌋ - ⌊(P.A - P.R) * (p : ℝ) ^ D⌋).toNat + 1)

omit [Fact p.Prime] in
theorem strip_subset_box (P : BoxParameters) (D : ℕ) {ω : PairSample B} (hω : ω ∈ P.truncatedStrip) : ω ∈ region p P D (box B p P D) := by
  have hq : (0 : ℝ) ≤ (p : ℝ) ^ D := by positivity
  have hFloorBounds : ∀ β, ⌊(P.A - P.R) * (p : ℝ) ^ D⌋ ≤ ⌊(ω β).1 * (p : ℝ) ^ D⌋ ∧
      ⌊(ω β).1 * (p : ℝ) ^ D⌋ ≤ ⌊(P.A + P.Δ) * (p : ℝ) ^ D⌋ := fun β => by
    have hWitness := hω.1 β
    have hx := hω.2 β
    simp only [pairSum] at hWitness
    exact ⟨Int.floor_mono (mul_le_mul_of_nonneg_right (by linarith [hWitness.1, hx.2]) hq),
      Int.floor_mono (mul_le_mul_of_nonneg_right (by linarith [hWitness.2, hx.1]) hq)⟩
  refine ⟨fun β => (gridIndex (p := p) P D ω β).toNat, Finset.mem_coe.2 (Fintype.mem_piFinset.2 fun β => ?_), fun β => ?_⟩
  · have := hFloorBounds β
    rw [Finset.mem_range, gridIndex]
    omega
  · have := hFloorBounds β
    simp only [gridIndex]
    omega

omit [Fact p.Prime] in
private theorem region_box_inter (P : BoxParameters) (D : ℕ) (H : Set (B → ℕ)) :
    region p P D (H ∩ box B p P D) ∩ P.truncatedStrip = region p P D H ∩ P.truncatedStrip := by
  refine Set.Subset.antisymm (fun ω ⟨⟨h, hh, e⟩, hω⟩ => ⟨⟨h, hh.1, e⟩, hω⟩) fun ω ⟨⟨h, hh, e⟩, hω⟩ => ?_
  obtain ⟨h', hh', e'⟩ := strip_subset_box (p := p) P D hω
  obtain rfl : h = h' := funext fun β => Nat.cast_injective (R := ℤ) ((e β).symm.trans (e' β))
  exact ⟨⟨h, ⟨hh, hh'⟩, e⟩, hω⟩

private theorem sum_grid_cells (P : BoxParameters) (D : ℕ) (s : Finset (B → ℕ)) :
    ∑ h ∈ s, X.tracedCellProjection P (region p P D {h}) = X.tracedCellProjection P (region p P D s) := by
  induction s using Finset.induction_on with
  | empty => exact (X.traceProjection_zero P (measurable_region P D _) fun ω ⟨⟨h, hh, _⟩, _⟩ => by simp at hh).symm
  | insert h s hs ih =>
    rw [Finset.sum_insert hs, ih, Finset.coe_insert, Set.insert_eq, region_union, X.traceProjection_union P
      (measurable_region P D _) (measurable_region P D _) (disjoint_regions P D (Set.disjoint_singleton_left.2 hs))]

private theorem mem_box_of_ne_zero (P : BoxParameters) (D : ℕ) (h : B → ℕ) (ne : X.tracedCellProjection P (region p P D {h}) ≠ 0) :
    h ∈ box B p P D := by
  by_contra hh
  refine ne (X.traceProjection_zero P (measurable_region P D _) ?_)
  rw [← region_box_inter]
  rintro ω ⟨⟨h', ⟨rfl, hb⟩, -⟩, -⟩
  exact hh hb

private def projectionFamily (P : BoxParameters) (D : ℕ) : (B → ℕ) →₀ (X.traceSpace P).toSubmoduleModel.endomorphismAlgebra :=
  Finsupp.onFinset (box B p P D) (fun h => X.tracedCellProjection P (region p P D {h})) (X.mem_box_of_ne_zero P D)

private theorem sum_projectionFamily (P : BoxParameters) (D : ℕ) : (X.projectionFamily P D).sum (fun _ f => f) = 1 := by
  rw [projectionFamily, Finsupp.onFinset_sum _ fun _ => rfl, sum_grid_cells,
    X.traceProjection_congr P (measurable_region P D _) .univ, tracedCellProjection, X.cell_action.1, InducedOperators.inducedOperator_one]
  rw [Set.univ_inter, Set.inter_eq_right]
  exact fun ω => strip_subset_box P D

private def cellGrading (P : BoxParameters) (D : ℕ) : GridProjections (X.traceSpace P) (B → ℕ) where
  π := X.projectionFamily P D
  idem h := (X.traceProjection_inter P (measurable_region P D _) (measurable_region P D _)).symm.trans (by rw [Set.inter_self]; rfl)
  orthogonal h h' ne := (X.traceProjection_inter P (measurable_region P D _) (measurable_region P D _)).symm.trans (by
    rw [(disjoint_regions P D (Set.disjoint_singleton.2 ne)).inter_eq]
    exact X.traceProjection_zero P .empty Set.inter_subset_left)
  total := X.sum_projectionFamily P D

private theorem cellGrading_apply (P : BoxParameters) (D : ℕ) (h : B → ℕ) :
    (X.cellGrading P D).π h = InducedOperators.inducedOperator (X.liftBase_le_ceiling P) (X.e (floorCell (p := p) D (floorLabel p P D h))) := by
  rw [← region_singleton]
  rfl

private theorem gridSpace_eq_traceCell (P : BoxParameters) (D : ℕ) (H : Set (B → ℕ)) :
    (X.cellGrading P D).gridSpace H = X.traceCell P (X.C.cell (region p P D H)) := by
  classical
  have pr : (X.cellGrading P D).projectGrid H = X.tracedCellProjection P (region p P D H) := by
    change (X.projectionFamily P D).sum _ = _
    rw [projectionFamily, Finsupp.onFinset_sum _ fun _ => by simp, ← Finset.sum_filter, sum_grid_cells]
    refine X.traceProjection_congr P (measurable_region P D _) (measurable_region P D _) ?_
    rw [← region_box_inter P D H, Finset.coe_filter, Set.inter_comm H]
    rfl
  rw [GridProjections.gridSpace, pr, X.tracedCellProjection_image P (measurable_region P D H)]

private theorem tracePolynomial (P : BoxParameters) {D : ℕ} {F : WittCoordinates.CoordinateFamily p B (PrimeFieldClosure p) → Ω.toSubmoduleModel.endomorphismAlgebra} (hF : X.BlockPolynomial D F)
    (keep : ∀ ξ, F ξ ∈ stabilizerPair (X.liftBase P) (X.M P)) :
    ∃ co : WittCoordinates.WittMultiIndex (slotDepth j) →₀ (X.traceSpace P).toSubmoduleModel.endomorphismAlgebra, (∀ ξ, InducedOperators.inducedOperator (X.liftBase_le_ceiling P) (F ξ) = evaluateAction co ξ) ∧
      ∀ I h h', (X.cellGrading P D).π h' * co I * (X.cellGrading P D).π h ≠ 0 →
        ∀ β, h' β * p ^ j β = h β * p ^ j β + WittCoordinates.slotDegree p I β := by
  refine InducedOperators.assemble_blocks (X.cellGrading P D) _ (fun I h h' => ∀ β, h' β * p ^ j β = h β * p ^ j β + WittCoordinates.slotDegree p I β)
    fun h h' => ?_
  obtain ⟨co, supp, val⟩ := hF (floorLabel p P D h) (floorLabel p P D h')
  have m := X.projection_stabilizes_pair P (measurable_floorCell (p := p) D (floorLabel p P D h))
  have m' := X.projection_stabilizes_pair P (measurable_floorCell (p := p) D (floorLabel p P D h'))
  have mem : ∀ I, co I ∈ stabilizerPair (X.liftBase P) (X.M P) :=
    InducedOperators.coeff_mem_of_values_mem (p := p) co (Subalgebra.toSubmodule _) fun ξ =>
      (Subalgebra.mem_toSubmodule _).2 (val ξ ▸ mul_mem (mul_mem m' (keep ξ)) m)
  refine ⟨co.mapRange _ InducedOperators.inducedOperator_zero, fun I hI β => ?_, fun ξ => ?_⟩
  · have := supp I (Finsupp.support_mapRange hI) β
    simp only [floorLabel] at this
    zify
    linear_combination -this
  · rw [InducedOperators.evaluateAction_induced _ co mem, ← val, InducedOperators.inducedOperator_mul (mul_mem m' (keep ξ)) m, InducedOperators.inducedOperator_mul m' (keep ξ), cellGrading_apply, cellGrading_apply]

private theorem block_zero {D c : ℕ} {f : Ω.toSubmoduleModel.endomorphismAlgebra} {β : B} (hf : ∀ a : ℝ,
      (X.C.cell {ω | a ≤ (ω β).1}).mapEnd f ≤ X.C.cell {ω | a - c / (p : ℝ) ^ D ≤ (ω β).1})
    {k k' : B → ℤ} (h : k' β + c < k β) : X.e (floorCell (p := p) D k') * f * X.e (floorCell (p := p) D k) = 0 := by
  have hq : (0 : ℝ) < (p : ℝ) ^ D := pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) D
  have m : ∀ a : ℝ, MeasurableSet {ω : PairSample B | a ≤ (ω β).1} := fun a =>
    measurableSet_le measurable_const (measurable_first β)
  have up : X.C.cell (floorCell (p := p) D k) ≤ X.C.cell {ω | k β / (p : ℝ) ^ D ≤ (ω β).1} :=
    X.cell_mono (measurable_floorCell D k) (m _) fun ω hω => (div_le_iff₀ hq).2 (hω β ▸ Int.floor_le _)
  rw [← Endomorphisms.image_top_eq_bot_iff, Sub.mapEnd_mul, Sub.mapEnd_mul, X.cell_action.2.2.2.1 _ (measurable_floorCell D k),
    ← le_bot_iff]
  refine (Endomorphisms.mapEnd_mono _ ((Endomorphisms.mapEnd_mono f up).trans (hf _))).trans ?_
  rw [X.cell_projection (measurable_floorCell D k') (m _), ← X.C.cell_empty]
  refine X.cell_mono ((measurable_floorCell D k').inter (m _)) .empty fun ω hω => ?_
  have low : k β / (p : ℝ) ^ D - c / (p : ℝ) ^ D ≤ (ω β).1 := hω.2
  rw [← sub_div, div_le_iff₀ hq] at low
  have : k β - c ≤ ⌊(ω β).1 * (p : ℝ) ^ D⌋ := Int.le_floor.2 (by exact_mod_cast low)
  rw [hω.1 β] at this
  omega
end GaussianModel

namespace Approximation
variable {X : GaussianModel p Ω j κ} {D c : ℕ} (u : Approximation X D c) (P : BoxParameters)
private theorem preserves_pair (ξ : WittCoordinates.CoordinateFamily p B (PrimeFieldClosure p)) : (u.U ξ).1 ∈ stabilizerPair (X.liftBase P) (X.M P) :=
  X.stabilizes_pair P (u.commutes_sum ξ) fun β a => (u.preserves_vertical_cut ξ β a).le

private theorem inverse_preserves_pair (ξ : WittCoordinates.CoordinateFamily p B (PrimeFieldClosure p)) : (u.U ξ)⁻¹.1 ∈ stabilizerPair (X.liftBase P) (X.M P) :=
  X.stabilizes_pair P (fun F hF => (u.commutes_sum ξ F hF).units_inv_left) fun β a => by
    conv_lhs => rw [← u.preserves_vertical_cut ξ β a]
    rw [← Sub.mapEnd_mul, Units.inv_mul, Sub.mapEnd_one]

private def inducedUnit (ξ : WittCoordinates.CoordinateFamily p B (PrimeFieldClosure p)) : (X.traceSpace P).toSubmoduleModel.endomorphismAlgebraˣ := InducedOperators.inducedUnit (u.U ξ) (u.preserves_pair P ξ) (u.inverse_preserves_pair P ξ)

private theorem defect_zero (ξ ε : WittCoordinates.CoordinateFamily p B (PrimeFieldClosure p)) (h h' : B → ℕ) (β : B) (hh : h β + (c + 1) < h' β) :
    (X.cellGrading P D).π h' * ((u.inducedUnit P ε)⁻¹ * (u.inducedUnit P ξ)⁻¹ * u.inducedUnit P (ξ + ε)).1 * (X.cellGrading P D).π h = 0 := by
  have m := fun h => X.projection_stabilizes_pair P (GaussianModel.measurable_floorCell (p := p) D (GaussianModel.floorLabel p P D h))
  have hInvs := mul_mem (u.inverse_preserves_pair P ε) (u.inverse_preserves_pair P ξ)
  have hProd := mul_mem hInvs (u.preserves_pair P (ξ + ε))
  have eq : ((u.inducedUnit P ε)⁻¹ * (u.inducedUnit P ξ)⁻¹ * u.inducedUnit P (ξ + ε)).1 =
      InducedOperators.inducedOperator (X.liftBase_le_ceiling P) ((u.U ε)⁻¹.1 * (u.U ξ)⁻¹.1 * (u.U (ξ + ε)).1) := by
    rw [InducedOperators.inducedOperator_mul hInvs (u.preserves_pair P _), InducedOperators.inducedOperator_mul (u.inverse_preserves_pair P ε) (u.inverse_preserves_pair P ξ)]
    rfl
  rw [eq, GaussianModel.cellGrading_apply, GaussianModel.cellGrading_apply, ← InducedOperators.inducedOperator_mul (m h') hProd, ← InducedOperators.inducedOperator_mul (mul_mem (m h') hProd) (m h),
    ← Units.val_mul, ← Units.val_mul, X.block_zero (u.defect_bound ξ ε β) (by simp only [GaussianModel.floorLabel]; omega), InducedOperators.inducedOperator_zero]
end Approximation

theorem extractCellGrid {X : GaussianModel p Ω j κ} {D c : ℕ} (u : Approximation X D c) (P : BoxParameters) :
    ∃ w : CellGrid (X.traceSpace P) j (c + 1),
      (∀ H : Set (B → ℕ), w.G.gridSpace H = X.traceCell P (X.C.cell {ω | ∃ h ∈ H, ∀ β, GaussianModel.gridIndex (p := p) P D ω β = h β})) ∧
      ∀ ξ S, S ≤ X.M P → (X.traceCell P S).mapEnd (w.U ξ).1 = X.traceCell P (S.mapEnd (u.U ξ).1) := by
  obtain ⟨co, val, hom⟩ := X.tracePolynomial P u.poly (u.preserves_pair P)
  obtain ⟨invCoeffs, val', hom'⟩ := X.tracePolynomial P u.inverse_poly (u.inverse_preserves_pair P)
  have zero : u.inducedUnit P 0 = 1 := Units.ext ((congrArg (fun v : Ω.toSubmoduleModel.endomorphismAlgebraˣ => InducedOperators.inducedOperator _ v.1) u.zero).trans InducedOperators.inducedOperator_one)
  exact ⟨⟨X.cellGrading P D, u.inducedUnit P, zero, co, invCoeffs, val, val', fun I h h' ne => ne.elim (hom I h h') (hom' I h h'),
    u.defect_zero P⟩, X.gridSpace_eq_traceCell P D, fun ξ S hS => InducedOperators.image_traceTo (u.preserves_pair P ξ) hS⟩
end LinearSystems.Coordinates.GaussianGrid
end

end RationalAbcReading.LocalGeometry
