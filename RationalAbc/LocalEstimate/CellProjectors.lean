import RationalAbc.LocalEstimate.CellImages

/-!
# A projection for each measurable cell

Project 11, P.M54727. Reading of Alpöge–Anonymous–Claude.
The subspaces of a measurable set and its complement are complementary.
Choose a projector for each such pair. To compare operators, refine two
measurable sets into the four cells of their common partition and test
on each cell. Intersections give products and disjoint unions give sums.
A subspace splits along every cell precisely when all these projectors
preserve it.
-/

noncomputable section

namespace RationalAbcReading.LocalGeometry

open MeasureTheory
namespace LinearSystems.Endomorphisms
universe u
open SubmoduleModel SubmoduleModel.Sub ValuedSpace

variable {R : Type} [CommRing R] {M : ValuedSpace.{u} R} {Ω : Type*} [MeasurableSpace Ω] (C : MeasureLattice Ω (M.Sub Unit))

theorem exists_cell_projectors : ∃ e : Set Ω → M.toSubmoduleModel.endomorphismAlgebra, ∀ E, MeasurableSet E →
    e E * e E = e E ∧ Sub.mapEnd (e E) ⊤ = C.cell E ∧ Sub.mapEnd (1 - e E) ⊤ = C.cell Eᶜ := by
  classical
  choose e he using fun E (hE : MeasurableSet E) => exists_projector_of_isCompl (C.cell_isCompl hE)
  exact ⟨fun E => if hE : MeasurableSet E then e E hE else 0, fun E hE => by simpa only [hE, dite_true] using he E hE⟩

theorem ext_on_refined_cells {E F : Set Ω} (hE : MeasurableSet E) (hF : MeasurableSet F) {f g : M.toSubmoduleModel.endomorphismAlgebra}
    (h : ∀ G, MeasurableSet G → (G ⊆ E ∨ G ⊆ Eᶜ) → (G ⊆ F ∨ G ⊆ Fᶜ) →
      ∀ x ∈ (C.cell G).1, f.1 (x ()) = g.1 (x ())) : f = g := by
  have part : ∀ G, MeasurableSet G → (G ⊆ E ∨ G ⊆ Eᶜ) → (G ⊆ F ∨ G ⊆ Fᶜ) → C.cell G ≤ comapEnd (f - g) ⊥ :=
    fun G hG s t x hx => mem_comapEnd.2 (mem_bot2.2 (funext fun _ => sub_eq_zero.2 (h G hG s t x hx)))
  have hEitherSide : ∀ G, MeasurableSet G → (G ⊆ E ∨ G ⊆ Eᶜ) → C.cell G ≤ comapEnd (f - g) ⊥ := fun G hG s => by
    rw [← Set.inter_union_compl G F, C.cellUnion _ _ (hG.inter hF) (hG.inter hF.compl)]
    exact sup_le (part _ (hG.inter hF) (s.imp Set.inter_subset_left.trans Set.inter_subset_left.trans)
      (.inl Set.inter_subset_right)) (part _ (hG.inter hF.compl)
      (s.imp Set.inter_subset_left.trans Set.inter_subset_left.trans) (.inr Set.inter_subset_right))
  rw [← sub_eq_zero, ← image_top_eq_bot_iff, ← le_bot_iff, gc_mapEnd_comapEnd, ← (C.cell_isCompl hE).sup_eq_top]
  exact sup_le (hEitherSide E hE (.inl subset_rfl)) (hEitherSide _ hE.compl (.inr subset_rfl))

section CellProjectors
variable {C} {e : Set Ω → M.toSubmoduleModel.endomorphismAlgebra} (he : ∀ E, MeasurableSet E →
  e E * e E = e E ∧ Sub.mapEnd (e E) ⊤ = C.cell E ∧ Sub.mapEnd (1 - e E) ⊤ = C.cell Eᶜ)
  {E F G : Set Ω} {x : Unit → M.W}
include he

theorem fixes_cell (hE : MeasurableSet E) (hG : MeasurableSet G) (hx : x ∈ (C.cell G).1) (h : G ⊆ E) :
    (e E).1 (x ()) = x () :=
  idempotent_fixes_image (he E hE).1 ((he E hE).2.1.ge (C.cell_mono_ae hG hE h.eventuallyLE hx)) ()

theorem kills_cell (hE : MeasurableSet E) (hG : MeasurableSet G) (hx : x ∈ (C.cell G).1) (h : G ⊆ Eᶜ) :
    (e E).1 (x ()) = 0 :=
  zero_on_image_of_mul_eq_zero (by rw [mul_sub, mul_one, (he E hE).1, sub_self])
    ((he E hE).2.2.ge (C.cell_mono_ae hG hE.compl h.eventuallyLE hx)) ()

theorem projector_univ : e Set.univ = 1 :=
  ext_on_refined_cells C .univ .univ fun G hG _ _ _ hx => fixes_cell he .univ hG hx G.subset_univ

theorem projector_inter (hE : MeasurableSet E) (hF : MeasurableSet F) : e (E ∩ F) = e E * e F := by
  refine ext_on_refined_cells C hE hF fun G hG s t x hx => ?_
  change _ = (e E).1 ((e F).1 (x ()))
  obtain t | t := t
  · rw [fixes_cell he hF hG hx t]
    obtain s | s := s
    · rw [fixes_cell he hE hG hx s, fixes_cell he (hE.inter hF) hG hx (Set.subset_inter s t)]
    · rw [kills_cell he hE hG hx s,
        kills_cell he (hE.inter hF) hG hx (s.trans (Set.compl_subset_compl.2 Set.inter_subset_left))]
  · rw [kills_cell he hF hG hx t, map_zero,
      kills_cell he (hE.inter hF) hG hx (t.trans (Set.compl_subset_compl.2 Set.inter_subset_right))]

theorem projector_union (hE : MeasurableSet E) (hF : MeasurableSet F) (h : Disjoint E F) : e (E ∪ F) = e E + e F := by
  refine ext_on_refined_cells C hE hF fun G hG s t x hx => ?_
  change _ = (e E).1 (x ()) + (e F).1 (x ())
  obtain s | s := s
  · rw [fixes_cell he hE hG hx s, kills_cell he hF hG hx (s.trans h.subset_compl_right), add_zero,
      fixes_cell he (hE.union hF) hG hx (s.trans Set.subset_union_left)]
  · rw [kills_cell he hE hG hx s, zero_add]
    obtain t | t := t
    · rw [fixes_cell he hF hG hx t, fixes_cell he (hE.union hF) hG hx (t.trans Set.subset_union_right)]
    · rw [kills_cell he hF hG hx t, kills_cell he (hE.union hF) hG hx (Set.compl_union E F ▸ Set.subset_inter s t)]

theorem respectsCells_iff_stable (S : M.Sub Unit) : C.RespectsCells S ↔ ∀ E, MeasurableSet E → Sub.mapEnd (e E) S ≤ S :=
  forall₂_congr fun E hE => by rw [mapEnd_le_iff_split (he E hE).1, (he E hE).2.1, (he E hE).2.2]
end CellProjectors

end LinearSystems.Endomorphisms

end RationalAbcReading.LocalGeometry
