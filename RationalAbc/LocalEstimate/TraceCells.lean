import RationalAbc.LocalEstimate.TraceModel
import Mathlib.MeasureTheory.Function.Floor

/-!
# Tracing a subspace that splits along all measurable cells

Project 11, P.M55470. Reading of Alpöge–Anonymous–Claude.
Suppose each grid subspace is the trace of its measurable preimage.
The projection onto one grid block and the traced cell projection
coincide. Indeed, each one kills the complementary image of the other.
The key set inclusion allows indices outside the natural numbers only
in the part removed by the quotient. The conclusion is stability of the
traced subspace under every grid projection.
-/

noncomputable section

namespace RationalAbcReading.LocalGeometry

open MeasureTheory
namespace PrimeGeometry.Estimates
open LinearSystems LinearSystems.ValuedSpace LinearSystems.SubmoduleModel LinearSystems.Coordinates.GaussianGrid

variable {B : Type} [Fintype B] [DecidableEq B] {p : ℕ} [Fact p.Prime] {j : B → ℕ}
  {Ω : ValuedSpace.{0} (PrimeFieldClosure p)} {κ : ℝ}

private def samplesWithIndexIn (P : BoxParameters) (D : ℕ) (H : Set (B → ℕ)) : Set (PairSample B) :=
  {ω | ∃ h ∈ H, ∀ β, GaussianModel.gridIndex (p := p) P D ω β = h β}

omit [Fintype B] [DecidableEq B] [Fact p.Prime] in
private theorem exists_nat_index (P : BoxParameters) (D : ℕ) {ω : PairSample B} (hω : ω ∈ P.truncatedStrip) :
    ∃ h : B → ℕ, ∀ β, GaussianModel.gridIndex (p := p) P D ω β = h β := by
  refine ⟨fun β => (GaussianModel.gridIndex (p := p) P D ω β).toNat, fun β => ?_⟩
  have hUpper := (hω.1 β).2
  have hx := (hω.2 β).1
  simp only [pairSum] at hUpper
  have : ⌊(ω β).1 * (p : ℝ) ^ D⌋ ≤ ⌊(P.A + P.Δ) * (p : ℝ) ^ D⌋ :=
    Int.floor_mono (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
  simp only [GaussianModel.gridIndex]
  omega

private theorem projection_preserves_pair (X : GaussianModel p Ω j κ) (P : BoxParameters) {E : Set (PairSample B)}
    (hE : MeasurableSet E) :
    X.e E ∈ stabilizerPair (X.liftBase P) (X.M P) :=
  ⟨(X.cell_action.2.2.2.2 _).1 (X.C.cell_isCellSplit P.measurable_outerRegion) E hE,
    (X.cell_action.2.2.2.2 _).1 (X.C.cell_isCellSplit (P.measurable_outerRegion.diff P.measurable_truncatedStrip)) E hE⟩

private def traceProjection (X : GaussianModel p Ω j κ) (P : BoxParameters) (E : Set (PairSample B)) : (X.traceSpace P).toSubmoduleModel.endomorphismAlgebra :=
  InducedOperators.inducedOperator (X.liftBase_le_ceiling P) (X.e E)

private theorem traceProjection_image (X : GaussianModel p Ω j κ) (P : BoxParameters) {E : Set (PairSample B)}
    (hE : MeasurableSet E) :
    Sub.mapEnd (traceProjection X P E) ⊤ = X.traceCell P (X.C.cell (E ∩ P.outerRegion)) := by
  have hM : MeasurableSet (P.outerRegion : Set (PairSample B)) := P.measurable_outerRegion
  have cut : (X.M P).mapEnd (X.e E) = X.C.cell (E ∩ P.outerRegion) := by
    rw [GaussianModel.M, ← X.cell_action.2.2.2.1 P.outerRegion hM, ← Sub.mapEnd_mul, ← X.cell_action.2.1 E P.outerRegion hE hM,
      X.cell_action.2.2.2.1 _ (hE.inter hM)]
  rw [← InducedOperators.trace_ceiling (X.liftBase_le_ceiling P), traceProjection,
    InducedOperators.image_traceTo (projection_preserves_pair X P hE) le_rfl, cut]

private theorem trace_stable (X : GaussianModel p Ω j κ) (P : BoxParameters) {S : Ω.Sub Unit}
    (hS : X.C.RespectsCells S) {E : Set (PairSample B)} (hE : MeasurableSet E) :
    (X.traceCell P S).mapEnd (traceProjection X P E) ≤ X.traceCell P S := by
  have hM : MeasurableSet (P.outerRegion : Set (PairSample B)) := P.measurable_outerRegion
  have key : ∀ T : Ω.Sub Unit, X.C.RespectsCells T → T.mapEnd (X.e E) ≤ T := fun T hT =>
    (X.cell_action.2.2.2.2 T).1 hT E hE
  have hMk : (X.M P).mapEnd (X.e E) ≤ X.M P := key _ (X.C.cell_isCellSplit hM)
  have hBase : (X.liftBase P).mapEnd (X.e E) ≤ X.liftBase P :=
    key _ (X.C.cell_isCellSplit (hM.diff P.measurable_truncatedStrip))
  have hSM : (S ⊓ X.M P).mapEnd (X.e E) ≤ S ⊓ X.M P :=
    le_inf ((Endomorphisms.mapEnd_mono _ inf_le_left).trans (key S hS))
      ((Endomorphisms.mapEnd_mono _ inf_le_right).trans hMk)
  rw [GaussianModel.traceCell, ← InducedOperators.trace_clip (X.liftBase_le_ceiling P) S, traceProjection,
    InducedOperators.image_traceTo (projection_preserves_pair X P hE) (sup_le inf_le_right (X.liftBase_le_ceiling P))]
  exact (traceTo (X.liftBase_le_ceiling P) Unit).mono
    ((Sub.gc_mapEnd_comapEnd (X.e E)).l_sup.trans_le (sup_le_sup hSM hBase))

theorem traceOfCellSets : TraceInput := by
  intro p _ B _ _ j Ω κ X P D G hG S hS i
  have hM : MeasurableSet (P.outerRegion : Set (PairSample B)) := P.measurable_outerRegion
  have hK : MeasurableSet (P.outerRegion \ P.truncatedStrip : Set (PairSample B)) := hM.diff P.measurable_truncatedStrip
  have hMeasurable : Measurable (GaussianModel.gridIndex (p := p) P D : PairSample B → B → ℤ) :=
    Measurable.of_eval fun β => (((measurable_pi_apply β).fst).mul_const _).floor.const_sub _
  have hRegion : ∀ H : Set (B → ℕ), MeasurableSet (samplesWithIndexIn (p := p) P D H) := fun H =>
    hMeasurable (MeasurableSet.of_discrete (s := {k : B → ℤ | ∃ h ∈ H, ∀ β, k β = (h β : ℤ)}))
  set E := samplesWithIndexIn (p := p) P D {i}
  set F := samplesWithIndexIn (p := p) P D {i}ᶜ
  have hE : MeasurableSet E := hRegion _
  have hF : MeasurableSet F := hRegion _
  have one : traceProjection X P E + traceProjection X P Eᶜ = 1 := by
    rw [traceProjection, traceProjection,
      ← InducedOperators.inducedOperator_add (projection_preserves_pair X P hE) (projection_preserves_pair X P hE.compl),
      ← X.cell_action.2.2.1 _ _ hE hE.compl disjoint_compl_right, Set.union_compl_self, X.cell_action.1,
      InducedOperators.inducedOperator_one]
  have hImage : Sub.mapEnd (traceProjection X P E) ⊤ ≤ G.gridSpace {i} := by
    rw [traceProjection_image X P hE, hG]
    exact (traceTo (X.liftBase_le_ceiling P) Unit).mono
      (X.C.cell_mono_ae (hE.inter hM) hE Set.inter_subset_left.eventuallyLE)
  have sub : Eᶜ ∩ P.outerRegion ⊆ F ∩ P.outerRegion ∪ P.outerRegion \ P.truncatedStrip := by
    rintro ω ⟨hω, hOuter⟩
    by_cases hR : ω ∈ P.truncatedStrip
    · obtain ⟨h, hIndex⟩ := exists_nat_index (p := p) P D hR
      refine Or.inl ⟨⟨h, fun hi => hω ⟨i, rfl, fun β => ?_⟩, hIndex⟩, hOuter⟩
      rw [hIndex β, Set.mem_singleton_iff.1 hi]
    · exact Or.inr ⟨hOuter, hR⟩
  have cells : X.C.cell (Eᶜ ∩ P.outerRegion) ⊓ X.M P ≤ X.C.cell F ⊓ X.M P ⊔ X.liftBase P := by
    rw [GaussianModel.M, GaussianModel.liftBase, ← X.C.cellInter _ _ hF hM, ← X.C.cellUnion _ _ (hF.inter hM) hK]
    exact inf_le_left.trans
      (X.C.cell_mono_ae (hE.compl.inter hM) ((hF.inter hM).union hK) sub.eventuallyLE)
  have hComplement : Sub.mapEnd (traceProjection X P Eᶜ) ⊤ ≤ G.gridSpace {i}ᶜ := by
    rw [traceProjection_image X P hE.compl, hG, InducedOperators.trace_le_iff]
    exact cells
  have hEmpty : G.projectGrid ∅ = 0 := by simp [GridProjections.projectGrid]
  have hMixed : G.π i * traceProjection X P Eᶜ = 0 := by
    rw [← Endomorphisms.image_top_eq_bot_iff, ← le_bot_iff, Sub.mapEnd_mul]
    refine (Endomorphisms.mapEnd_mono _ hComplement).trans (le_of_eq ?_)
    rw [GridProjections.gridSpace, ← Sub.mapEnd_mul, ← G.projectGrid_singleton, G.projectGrid_mul, Set.inter_compl_self, hEmpty,
      Endomorphisms.image_top_eq_bot_iff]
  have hMixedRev : G.projectGrid {i}ᶜ * traceProjection X P E = 0 := by
    rw [← Endomorphisms.image_top_eq_bot_iff, ← le_bot_iff, Sub.mapEnd_mul]
    refine (Endomorphisms.mapEnd_mono _ hImage).trans (le_of_eq ?_)
    rw [GridProjections.gridSpace, ← Sub.mapEnd_mul, G.projectGrid_mul, Set.compl_inter_self, hEmpty,
      Endomorphisms.image_top_eq_bot_iff]
  have split : G.π i + G.projectGrid {i}ᶜ = 1 := by
    rw [← G.projectGrid_singleton, ← G.projectGrid_union disjoint_compl_right, Set.union_compl_self, G.projectGrid_univ]
  have eq : G.π i = traceProjection X P E :=
    calc G.π i = G.π i * (traceProjection X P E + traceProjection X P Eᶜ) := by rw [one, mul_one]
      _ = G.π i * traceProjection X P E := by rw [mul_add, hMixed, add_zero]
      _ = (G.π i + G.projectGrid {i}ᶜ) * traceProjection X P E := by rw [add_mul, hMixedRev, add_zero]
      _ = traceProjection X P E := by rw [split, one_mul]
  rw [eq]
  exact trace_stable X P hS hE

end PrimeGeometry.Estimates

end RationalAbcReading.LocalGeometry
