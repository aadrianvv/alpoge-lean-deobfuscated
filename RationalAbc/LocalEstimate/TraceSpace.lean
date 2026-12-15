import RationalAbc.LocalEstimate.MeasuredCompletion
import RationalAbc.LocalEstimate.GeometryModel

/-!
# The subquotient between two nested subspaces

Readings of Alpöge–Anonymous–Claude, project 11.
Given b ≤ a, trace a subspace S into a/b by taking its part inside a
and then quotienting by b. The lift back to the original lattice is
(S ⊓ a) ⊔ b for one coordinate. Several coordinates use the corresponding
powers of a and b. The subquotient inherits the relative valuation by
lifting both arguments to the interval between b and a.
-/

noncomputable section

namespace RationalAbcReading.LocalGeometry

open LinearSystems.Coordinates.GaussianGrid LinearSystems.Coordinates.WittCoordinates

open LinearSystems.Coordinates (LatticeExpression)

-- Project 11 · P.M87874 · lines 10–14, 22–27, 66, 93
section
namespace LinearSystems
universe u

namespace MeasuredSystem
variable {R : Type} [CommRing R] (M : MeasuredSystem.{u} R) {ι κ : Type} [Fintype ι] [Fintype κ]
theorem rel_eq_of_inf_eq {A B B' : M.toSubmoduleModel.Sub ι} (h : A ⊓ B = A ⊓ B') : M.rel A B = M.rel A B' := by
  rw [← M.rel_inf_right_eq, h, M.rel_inf_right_eq]
theorem rel_mono_left {A A' : M.toSubmoduleModel.Sub ι} (h : A ≤ A') (B : M.toSubmoduleModel.Sub ι) : M.rel A B ≤ M.rel A' B := by
  simpa [M.relative_zero h] using M.rel_triangle A A' B
theorem rel_anti_right (A : M.toSubmoduleModel.Sub ι) {B B' : M.toSubmoduleModel.Sub ι} (h : B ≤ B') : M.rel A B' ≤ M.rel A B := by
  simpa [M.relative_zero h] using M.rel_triangle A B B'
end MeasuredSystem
end LinearSystems
end

-- Project 11 · P.M31633 · lines 10–13, 40–41, 46–48, 54–69, 76–77, 80–81, 115–122, 128–134
section
namespace LinearSystems.Subquotients
universe u
open SubmoduleModel SubmoduleModel.Sub
variable {R : Type} [CommRing R] {M : SubmoduleModel.{u} R} {ι ι' κ J : Type} [Fintype ι] [Fintype ι'] [Fintype κ] [Fintype J]
theorem rowProduct_mono {A B : M.Sub κ} (h : B ≤ A) : B.rowProductSubmodule ι ≤ A.rowProductSubmodule ι :=
  fun _ hx => mem_rowProductSubmodule_iff.2 fun i => h (mem_rowProductSubmodule_iff.1 hx i)
omit [Fintype ι] in
theorem selectionMatrix_mul_symm [DecidableEq ι] (e : ι ≃ κ) : selectionMatrix R e * selectionMatrix R e.symm = 1 := by
  rw [selection_mul_selection, e.symm_comp_self, selection_id]
theorem comap_reindex_symm (e : ι ≃ κ) (A : M.Sub ι) : (A.comap2 (selectionMatrix R e)).comap2 (selectionMatrix R e.symm) = A := by
  classical rw [comap_comap, selectionMatrix_mul_symm, comap_one]

theorem comap_reindex_le_iff (e : ι ≃ κ) {A B : M.Sub ι} : A.comap2 (selectionMatrix R e) ≤ B.comap2 (selectionMatrix R e) ↔ A ≤ B :=
  ⟨fun h => by simpa only [comap_reindex_symm] using comap_mono2 (selectionMatrix R e.symm) h, comap_mono2 _⟩

def reindex (e : ι ≃ κ) : M.Sub ι ≃o M.Sub κ where
  toFun A := A.comap2 (selectionMatrix R e)
  invFun B := B.comap2 (selectionMatrix R e.symm)
  left_inv := comap_reindex_symm e
  right_inv := comap_reindex_symm e.symm
  map_rel_iff' := comap_reindex_le_iff e

theorem mem_reindex {e : ι ≃ κ} {A : M.Sub ι} {x} : x ∈ (reindex e A).1 ↔ (fun i => x (e i)) ∈ A.1 := mem_comap_reindex
theorem mem_reindex_symm {e : ι ≃ κ} {A : M.Sub κ} {x} : x ∈ ((reindex e).symm A).1 ↔ (fun i => x (e.symm i)) ∈ A.1 :=
  mem_comap_reindex
def up (ι : Type) [Fintype ι] : M.Sub ι ≃o M.Sub (ι × Unit) := reindex (Equiv.prodPUnit ι).symm
theorem mem_up {A : M.Sub ι} {x} : x ∈ (up ι A).1 ↔ (fun i => x (i, ())) ∈ A.1 := mem_reindex
theorem up_pow (U : M.Sub Unit) : up ι (U.pow ι) = U.rowProductSubmodule ι :=
  Sub.ext fun _ => mem_up.trans (mem_pow_iff.trans mem_rowProductSubmodule_iff.symm)
section SubmoduleSequence
variable {A B : M.Sub κ} {hBA : B ≤ A}
theorem quotientEmbed_le_rowProductSubmodule (S : (SubmoduleModel.subquotientModel A B hBA).Sub ι) : quotientEmbed S ≤ A.rowProductSubmodule ι := by
  rw [← quotientEmbed_top (hBA := hBA)]; exact quotientEmbed_le_iff.2 le_top
theorem rowProductSubmodule_le_quotientEmbed (S : (SubmoduleModel.subquotientModel A B hBA).Sub ι) : B.rowProductSubmodule ι ≤ quotientEmbed S := by
  rw [← quotientEmbed_bot (hBA := hBA)]; exact quotientEmbed_le_iff.2 bot_le
theorem quotientEmbed_quotientOf_of_between {X : M.Sub (ι × κ)} (h₁ : B.rowProductSubmodule ι ≤ X) (h₂ : X ≤ A.rowProductSubmodule ι) :
    quotientEmbed (quotientOf hBA X) = X := by rw [quotientEmbed_quotientOf, inf_eq_left.2 h₂, sup_eq_left.2 h₁]
end SubmoduleSequence

theorem embed_trace_up {a b : M.Sub Unit} (h : b ≤ a) (S : M.Sub ι) :
    quotientEmbed (quotientOf h (up ι S)) = up ι (S ⊓ a.pow ι ⊔ b.pow ι) := by
  rw [quotientEmbed_quotientOf, OrderIso.map_sup, OrderIso.map_inf, up_pow, up_pow]

end LinearSystems.Subquotients
end

-- Project 11 · P.M29268 · lines 7–13, 40–79
section
open Filter Topology
open scoped NNReal ENNReal BigOperators
namespace LinearSystems.Subquotients
universe u
open SubmoduleModel SubmoduleModel.Sub
variable {R : Type} [CommRing R]
section SubmoduleSequence
variable {κ : Type} [Fintype κ]

theorem measured_subquotient (M : MeasuredSystem.{u} R) (A B : M.toSubmoduleModel.Sub κ) (hBA : B ≤ A) :
    IsMeasuredSystem (SubmoduleModel.subquotientModel A B hBA) fun S T => M.rel (quotientEmbed S) (quotientEmbed T) where
  relative_zero h := M.relative_zero (quotientEmbed_le_iff.2 h)
  rel_inf_right_eq S T := by rw [quotientEmbed_inf, M.rel_inf_right_eq]
  rel_add h h' := M.rel_add (quotientEmbed_le_iff.2 h) (quotientEmbed_le_iff.2 h')
  rel_map t S T := by
    rw [quotientEmbed_sup, quotientEmbed_map, quotientEmbed_comap, sup_assoc, sup_eq_right.2 (rowProductSubmodule_le_quotientEmbed T), M.rel_map]
    refine M.rel_eq_of_inf_eq ?_
    rw [inf_comm (Sub.comap2 _ _), ← inf_assoc, inf_eq_left.2 (quotientEmbed_le_rowProductSubmodule S)]

theorem complete_subquotient (M : StrictMeasuredSystem.{u} R) (A B : M.toSubmoduleModel.Sub κ) (hBA : B ≤ A) (h : M.rel A B ≠ ∞) (h') :
    IsStrictCompleteFinite (MeasuredSystem.ofLaws (SubmoduleModel.subquotientModel A B hBA) (fun S T => M.rel (quotientEmbed S) (quotientEmbed T)) h') where
  strict e := quotientEmbed_le_iff.1 (M.strict e)
  complete :=
    { up S hS hb := by
        obtain ⟨X, h₀, lim⟩ := M.complete.up (fun n => quotientEmbed (S n)) (fun _ _ l => quotientEmbed_le_iff.2 (hS l)) hb
        have low : B.rowProductSubmodule _ ≤ X := (rowProductSubmodule_le_quotientEmbed (S 0)).trans (M.strict (h₀ 0))
        have high : X ≤ A.rowProductSubmodule _ := M.strict <| le_zero_iff.1 <|
          ge_of_tendsto' lim fun n => M.rel_anti_right X (quotientEmbed_le_rowProductSubmodule (S n))
        refine ⟨quotientOf hBA X, ?_⟩
        change (∀ n, M.rel _ (quotientEmbed _) = 0) ∧ Tendsto (fun n => M.rel (quotientEmbed _) _) _ _
        rw [quotientEmbed_quotientOf_of_between low high]
        exact ⟨h₀, lim⟩
      down S hS hb := by
        obtain ⟨X, h₀, lim⟩ := M.complete.down (fun n => quotientEmbed (S n)) (fun _ _ l => quotientEmbed_le_iff.2 (hS l)) hb
        have high : X ≤ A.rowProductSubmodule _ := (M.strict (h₀ 0)).trans (quotientEmbed_le_rowProductSubmodule (S 0))
        have low : B.rowProductSubmodule _ ≤ X := M.strict <| le_zero_iff.1 <|
          ge_of_tendsto' lim fun n => M.rel_mono_left (rowProductSubmodule_le_quotientEmbed (S n)) X
        refine ⟨quotientOf hBA X, ?_⟩
        change (∀ n, M.rel (quotientEmbed _) _ = 0) ∧ Tendsto (fun n => M.rel _ (quotientEmbed _)) _ _
        rw [quotientEmbed_quotientOf_of_between low high]
        exact ⟨h₀, lim⟩ }
  fin := by
    change M.rel (quotientEmbed _) (quotientEmbed _) ≠ ∞
    rw [quotientEmbed_top, quotientEmbed_bot, M.rel_rowProductSubmodule]
    simpa using h
end SubmoduleSequence
end LinearSystems.Subquotients
end

-- Project 11 · P.M24813 · lines 9–13, 28–49, 56–60, 128–129, 167, 174–179, 191–194, 201–203
section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
namespace LinearSystems
universe u
namespace StrictMeasuredSystem
variable {R : Type} [CommRing R] (M : StrictMeasuredSystem.{u} R) {κ : Type} [Fintype κ] (A B : M.toSubmoduleModel.Sub κ) (hBA : B ≤ A)
theorem measured_subquotient : IsMeasuredSystem (SubmoduleModel.subquotientModel A B hBA) fun S T =>
    M.rel (⟨SubmoduleModel.quotientLift A B S.1, S.2⟩ : M.toSubmoduleModel.Sub (_ × κ)) ⟨SubmoduleModel.quotientLift A B T.1, T.2⟩ :=
  Subquotients.measured_subquotient M.toMeasuredSystem A B hBA
theorem complete_subquotient (h : M.rel A B ≠ ∞) : IsStrictCompleteFinite (MeasuredSystem.ofLaws (SubmoduleModel.subquotientModel A B hBA) (fun S T =>
    M.rel (⟨SubmoduleModel.quotientLift A B S.1, S.2⟩ : M.toSubmoduleModel.Sub (_ × κ)) ⟨SubmoduleModel.quotientLift A B T.1, T.2⟩) (measured_subquotient M A B hBA)) :=
  Subquotients.complete_subquotient M A B hBA h _
def subquotientModel (h : M.rel A B ≠ ∞) : ValuedSpace.{u} R := ValuedSpace.ofLaws (MeasuredSystem.ofLaws (SubmoduleModel.subquotientModel A B hBA) (fun S T =>
    M.rel (⟨SubmoduleModel.quotientLift A B S.1, S.2⟩ : M.toSubmoduleModel.Sub (_ × κ)) ⟨SubmoduleModel.quotientLift A B T.1, T.2⟩) (measured_subquotient M A B hBA))
  (complete_subquotient M A B hBA h)
variable {M A B hBA} {h : M.rel A B ≠ ∞} {ι ι' : Type} [Fintype ι] [Fintype ι']
def lift (S : (M.subquotientModel A B hBA h).Sub ι) : M.toSubmoduleModel.Sub (ι × κ) := SubmoduleModel.quotientEmbed (hBA := hBA) S
def traceSubspace (hBA : B ≤ A) (h : M.rel A B ≠ ∞) (X : M.toSubmoduleModel.Sub (ι × κ)) : (M.subquotientModel A B hBA h).Sub ι := SubmoduleModel.quotientOf hBA X
theorem rel_lift (S T : (M.subquotientModel A B hBA h).Sub ι) : (M.subquotientModel A B hBA h).rel S T = M.rel (lift S) (lift T) := rfl
theorem lift_le_iff {S T : (M.subquotientModel A B hBA h).Sub ι} : lift S ≤ lift T ↔ S ≤ T := SubmoduleModel.quotientEmbed_le_iff
theorem lift_injective : Function.Injective (lift : (M.subquotientModel A B hBA h).Sub ι → _) :=
  fun _ _ e => le_antisymm (lift_le_iff.1 e.le) (lift_le_iff.1 e.ge)
theorem lift_inf (S T : (M.subquotientModel A B hBA h).Sub ι) : lift (S ⊓ T) = lift S ⊓ lift T := SubmoduleModel.quotientEmbed_inf S T
theorem lift_sup (S T : (M.subquotientModel A B hBA h).Sub ι) : lift (S ⊔ T) = lift S ⊔ lift T := SubmoduleModel.quotientEmbed_sup S T
theorem lift_top : lift (⊤ : (M.subquotientModel A B hBA h).Sub ι) = A.rowProductSubmodule ι := SubmoduleModel.quotientEmbed_top
theorem lift_bot : lift (⊥ : (M.subquotientModel A B hBA h).Sub ι) = B.rowProductSubmodule ι := SubmoduleModel.quotientEmbed_bot
theorem lift_traceSubspace (X : M.toSubmoduleModel.Sub (ι × κ)) : lift (traceSubspace hBA h X) = X ⊓ A.rowProductSubmodule ι ⊔ B.rowProductSubmodule ι := SubmoduleModel.quotientEmbed_quotientOf X
theorem traceSubspace_mono {X Y : M.toSubmoduleModel.Sub (ι × κ)} (l : X ≤ Y) : traceSubspace hBA h X ≤ traceSubspace hBA h Y := SubmoduleModel.quotientOf_mono l
theorem length_eq_rel_lift (S : (M.subquotientModel A B hBA h).Sub ι) : ValuedSpace.subspaceLength S = (M.rel (lift S) (B.rowProductSubmodule ι)).toReal := by
  rw [ValuedSpace.subspaceLength, rel_lift, lift_bot]
end StrictMeasuredSystem
namespace ValuedSpace
variable {R : Type} [CommRing R]
def subquotient (M : ValuedSpace.{u} R) (b a : M.Sub Unit) (h : b ≤ a) : ValuedSpace.{u} R := M.toStrictMeasuredSystem.subquotientModel a b h (rel_ne_top _ _)
def traceTo {M : ValuedSpace.{u} R} {b a : M.Sub Unit} (h : b ≤ a) (ι : Type) [Fintype ι] :
    M.Sub ι →o (M.subquotient b a h).Sub ι where
  toFun S := StrictMeasuredSystem.traceSubspace h (rel_ne_top _ _) (S.comap2 (selectionMatrix R fun i => (i, ())))
  monotone' _ _ l := StrictMeasuredSystem.traceSubspace_mono (SubmoduleModel.Sub.comap_mono2 _ l)
private theorem lift_traceTo {M : ValuedSpace.{u} R} {b a : M.Sub Unit} (h : b ≤ a) {ι : Type} [Fintype ι] (S : M.Sub ι) :
    StrictMeasuredSystem.lift (traceTo h ι S) = Subquotients.up ι (S ⊓ a.pow ι ⊔ b.pow ι) := Subquotients.embed_trace_up h S
theorem traceTo_top {M : ValuedSpace.{u} R} {b a : M.Sub Unit} (h : b ≤ a) (ι : Type) [Fintype ι] :
    traceTo h ι ⊤ = ⊤ := by
  refine StrictMeasuredSystem.lift_injective ((lift_traceTo h ⊤).trans (Eq.trans ?_ StrictMeasuredSystem.lift_top.symm))
  rw [top_inf_eq, sup_eq_left.2 (SubmoduleModel.Sub.pow_mono h), Subquotients.up_pow]
end ValuedSpace

end LinearSystems
end

-- Project 11 · P.M21307 · lines 9–26, 34–35, 70
section
open scoped NNReal ENNReal BigOperators
namespace LinearSystems.Subquotients
universe u
open SubmoduleModel SubmoduleModel.Sub ValuedSpace
variable {R : Type} [CommRing R] {M : ValuedSpace.{u} R} {ι κ : Type} [Fintype ι] [Fintype κ]

section Trace
variable {b a : M.Sub Unit} {h : b ≤ a}

def liftFromQuotient (T : (M.subquotient b a h).Sub ι) : M.Sub ι := (up ι).symm (StrictMeasuredSystem.lift T)

theorem up_liftFromQuotient (T : (M.subquotient b a h).Sub ι) : up ι (liftFromQuotient T) = StrictMeasuredSystem.lift T := (up ι).apply_symm_apply _
theorem liftFromQuotient_le_iff {S T : (M.subquotient b a h).Sub ι} : liftFromQuotient S ≤ liftFromQuotient T ↔ S ≤ T := (up ι).symm.le_iff_le.trans StrictMeasuredSystem.lift_le_iff
theorem liftFromQuotient_injective : Function.Injective (liftFromQuotient : (M.subquotient b a h).Sub ι → M.Sub ι) :=
  fun _ _ e => le_antisymm (liftFromQuotient_le_iff.1 e.le) (liftFromQuotient_le_iff.1 e.ge)
theorem liftFromQuotient_traceTo (S : M.Sub ι) : liftFromQuotient (traceTo h ι S) = S ⊓ a.pow ι ⊔ b.pow ι :=
  (up ι).symm_apply_eq.2 (embed_trace_up h S)
theorem mem_liftFromQuotient {T : (M.subquotient b a h).Sub ι} {x} : x ∈ (liftFromQuotient T).1 ↔ (fun p => x p.1) ∈ (StrictMeasuredSystem.lift T).1 :=
  mem_reindex_symm
end Trace
end LinearSystems.Subquotients
end

-- Project 11 · P.M53795 · lines 11–18, 59–60, 63–65, 92
section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
namespace LinearSystems
universe u

namespace ValuedSpace
variable {R : Type} [CommRing R] {M N : ValuedSpace.{u} R} {ι κ : Type} [Fintype ι] [Fintype κ]
section Trace
variable {b a : M.Sub Unit} (h : b ≤ a)
theorem traceTo_le_iff {S T : M.Sub ι} :
    traceTo h ι S ≤ traceTo h ι T ↔ S ⊓ a.pow ι ≤ T ⊓ a.pow ι ⊔ b.pow ι := by
  rw [← Subquotients.liftFromQuotient_le_iff, Subquotients.liftFromQuotient_traceTo, Subquotients.liftFromQuotient_traceTo, sup_le_iff, and_iff_left le_sup_right]
end Trace
end ValuedSpace
end LinearSystems
end

end RationalAbcReading.LocalGeometry
