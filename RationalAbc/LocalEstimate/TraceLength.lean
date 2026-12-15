import RationalAbc.LocalEstimate.TraceModel

/-!
# Length of the trace

Readings of Alpöge–Anonymous–Claude, project 11.
Reindexing preserves relative length. Trace to the interval b ≤ a
and remove the extra unit coordinate. The resulting length is
the length inside a minus the length inside b. The private helper
for lifting this trace is repeated from P.M24813:178–179.
-/

noncomputable section

namespace RationalAbcReading.LocalGeometry

open LinearSystems.Coordinates.GaussianGrid LinearSystems.Coordinates.WittCoordinates

open LinearSystems.Coordinates (LatticeExpression)

-- Project 11 · P.M87874 · lines 7–21, 28–44, 66–69, 74–76, 91–93
section
open scoped ENNReal
namespace LinearSystems
universe u

namespace MeasuredSystem
variable {R : Type} [CommRing R] (M : MeasuredSystem.{u} R) {ι κ : Type} [Fintype ι] [Fintype κ]
open SubmoduleModel SubmoduleModel.Sub

theorem rel_self (A : M.toSubmoduleModel.Sub ι) : M.rel A A = 0 := M.relative_zero le_rfl
theorem rel_sup_left (A B : M.toSubmoduleModel.Sub ι) : M.rel (A ⊔ B) B = M.rel A B := by
  classical
  simpa only [Sub.map_one2, comap_one] using M.rel_map 1 A B
theorem rel_sup_right (A B : M.toSubmoduleModel.Sub ι) : M.rel (B ⊔ A) B = M.rel A B := by rw [sup_comm, rel_sup_left]
theorem rel_map_eq_rel_comap (t : Matrix κ ι R) (A : M.toSubmoduleModel.Sub ι) (B : M.toSubmoduleModel.Sub κ) :
    M.rel (A.map t) B = M.rel A (B.comap2 t) := by rw [← M.rel_map, rel_sup_left]
theorem rel_map_map (t : Matrix κ ι R) (A B : M.toSubmoduleModel.Sub ι) :
    M.rel (A.map t) (B.map t) = M.rel A (B ⊔ comap2 t ⊥) := by rw [rel_map_eq_rel_comap, comap_map_eq2]
theorem rel_map_map_of_le (t : Matrix κ ι R) {A B : M.toSubmoduleModel.Sub ι} (h : B ≤ A) :
    M.rel (A.map t) (B.map t) = M.rel A (B ⊔ A ⊓ comap2 t ⊥) := by
  rw [rel_map_map, ← M.rel_inf_right_eq, inf_comm A, sup_inf_assoc_of_le _ h, inf_comm A]
theorem rel_eq_map_add_kernel (t : Matrix κ ι R) {A B : M.toSubmoduleModel.Sub ι} (h : B ≤ A) :
    M.rel A B = M.rel (A.map t) (B.map t) + M.rel (A ⊓ comap2 t ⊥) B := by
  rw [M.rel_map_map_of_le t h, M.rel_add (le_sup_left : B ≤ B ⊔ A ⊓ comap2 t ⊥) (sup_le h inf_le_left),
    rel_sup_right]
theorem rel_map_map_of_inf_eq_bot (t : Matrix κ ι R) {A B : M.toSubmoduleModel.Sub ι} (h : (A ⊔ B) ⊓ comap2 t ⊥ = ⊥) :
    M.rel (A.map t) (B.map t) = M.rel A B := by
  rw [← rel_sup_left, ← Sub.map_sup2, M.rel_map_map_of_le t le_sup_right, h, sup_bot_eq, rel_sup_left]
theorem rel_map_map_of_leftInverse [DecidableEq ι] {t : Matrix κ ι R} {s : Matrix ι κ R} (h : s * t = 1)
    (A B : M.toSubmoduleModel.Sub ι) : M.rel (A.map t) (B.map t) = M.rel A B :=
  M.rel_map_map_of_inf_eq_bot t (by rw [comap_bot_of_leftInverse h, inf_bot_eq])
end MeasuredSystem

namespace ValuedSpace
variable {R : Type} [CommRing R] {M : ValuedSpace.{u} R} {ι κ : Type} [Fintype ι] [Fintype κ]
theorem rel_toReal_of_le {A B : M.Sub ι} (h : B ≤ A) : (M.rel A B).toReal = subspaceLength A - subspaceLength B := by
  rw [subspaceLength, M.rel_add (bot_le : ⊥ ≤ B) h, ENNReal.toReal_add (rel_ne_top _ _) (rel_ne_top _ _), subspaceLength,
    add_sub_cancel_right]
end ValuedSpace

end LinearSystems
end

-- Project 11 · P.M31633 · lines 10–13, 50–52, 71–74, 86, 111–113, 134
section
namespace LinearSystems.Subquotients
universe u
open SubmoduleModel SubmoduleModel.Sub
variable {R : Type} [CommRing R] {M : SubmoduleModel.{u} R} {ι ι' κ J : Type} [Fintype ι] [Fintype ι'] [Fintype κ] [Fintype J]
theorem comap_eq_map_reindex_symm (e : ι ≃ κ) (A : M.Sub ι) : A.comap2 (selectionMatrix R e) = A.map (selectionMatrix R e.symm) := by
  classical
  exact (map_eq_comap_of_inverse (selectionMatrix_mul_symm e.symm) (selectionMatrix_mul_symm e) A).symm
theorem rel_reindex (N : MeasuredSystem.{u} R) (e : ι ≃ κ) (A B : N.toSubmoduleModel.Sub ι) : N.rel (reindex e A) (reindex e B) = N.rel A B := by
  classical
  change N.rel (A.comap2 (selectionMatrix R e)) (B.comap2 (selectionMatrix R e)) = _
  rw [comap_eq_map_reindex_symm, comap_eq_map_reindex_symm, N.rel_map_map_of_leftInverse (selectionMatrix_mul_symm e)]
theorem rel_up (N : MeasuredSystem.{u} R) (A B : N.toSubmoduleModel.Sub ι) : N.rel (up ι A) (up ι B) = N.rel A B := rel_reindex N _ A B
theorem rel_toReal_clip {N : ValuedSpace.{u} R} (S : N.Sub ι) {a b : N.Sub ι} (h : b ≤ a) :
    (N.rel (S ⊓ a ⊔ b) b).toReal = ValuedSpace.subspaceLength (S ⊓ a) - ValuedSpace.subspaceLength (S ⊓ b) := by
  rw [N.rel_sup_left, ← N.rel_inf_right_eq, ValuedSpace.rel_toReal_of_le inf_le_left, inf_assoc, inf_eq_right.2 h]
end LinearSystems.Subquotients
end

-- Project 11 · P.M24813 · lines 9–13, 128–129, 178–183, 195–198, 201–203
section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
namespace LinearSystems
universe u
namespace ValuedSpace
variable {R : Type} [CommRing R]
private theorem lift_traceTo {M : ValuedSpace.{u} R} {b a : M.Sub Unit} (h : b ≤ a) {ι : Type} [Fintype ι] (S : M.Sub ι) :
    StrictMeasuredSystem.lift (traceTo h ι S) = Subquotients.up ι (S ⊓ a.pow ι ⊔ b.pow ι) := Subquotients.embed_trace_up h S
theorem length_traceTo {M : ValuedSpace.{u} R} {b a : M.Sub Unit} (h : b ≤ a) {ι : Type} [Fintype ι] (S : M.Sub ι) :
    subspaceLength (traceTo h ι S) = subspaceLength (S ⊓ a.pow ι) - subspaceLength (S ⊓ b.pow ι) := by
  refine (StrictMeasuredSystem.length_eq_rel_lift _).trans ?_
  rw [lift_traceTo, ← Subquotients.up_pow, Subquotients.rel_up, Subquotients.rel_toReal_clip S (SubmoduleModel.Sub.pow_mono h)]
theorem traceTo_bot {M : ValuedSpace.{u} R} {b a : M.Sub Unit} (h : b ≤ a) (ι : Type) [Fintype ι] :
    traceTo h ι ⊥ = ⊥ := by
  refine StrictMeasuredSystem.lift_injective ((lift_traceTo h ⊥).trans (Eq.trans ?_ StrictMeasuredSystem.lift_bot.symm))
  rw [bot_inf_eq, bot_sup_eq, Subquotients.up_pow]
end ValuedSpace

end LinearSystems
end

-- Project 11 · P.M21307 · lines 9–17, 27–28, 70
section
open scoped NNReal ENNReal BigOperators
namespace LinearSystems.Subquotients
universe u
open SubmoduleModel SubmoduleModel.Sub ValuedSpace
variable {R : Type} [CommRing R] {M : ValuedSpace.{u} R} {ι κ : Type} [Fintype ι] [Fintype κ]

section Trace
variable {b a : M.Sub Unit} {h : b ≤ a}
theorem liftFromQuotient_inf (S T : (M.subquotient b a h).Sub ι) : liftFromQuotient (S ⊓ T) = liftFromQuotient S ⊓ liftFromQuotient T :=
  (congrArg (up ι).symm (StrictMeasuredSystem.lift_inf S T)).trans ((up ι).symm.map_inf _ _)
end Trace
end LinearSystems.Subquotients
end

-- Project 11 · P.M53795 · lines 11–18, 59–60, 66–71, 92
section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
namespace LinearSystems
universe u

namespace ValuedSpace
variable {R : Type} [CommRing R] {M N : ValuedSpace.{u} R} {ι κ : Type} [Fintype ι] [Fintype κ]
section Trace
variable {b a : M.Sub Unit} (h : b ≤ a)
theorem traceTo_inf {S T : M.Sub ι} (hT : b.pow ι ≤ T) :
    traceTo h ι (S ⊓ T) = traceTo h ι S ⊓ traceTo h ι T := by
  have hb : b.pow ι ≤ T ⊓ a.pow ι := le_inf hT (SubmoduleModel.Sub.pow_mono h)
  refine Subquotients.liftFromQuotient_injective ?_
  rw [Subquotients.liftFromQuotient_inf, Subquotients.liftFromQuotient_traceTo, Subquotients.liftFromQuotient_traceTo, Subquotients.liftFromQuotient_traceTo, sup_eq_left.2 hb, sup_comm (S ⊓ _),
    sup_inf_assoc_of_le _ hb, ← inf_inf_distrib_right, sup_comm]
end Trace
end ValuedSpace
end LinearSystems
end

-- Project 11 · P.M07586 · lines 7–14, 25–27, 92, 170
section
open Filter Topology
namespace LinearSystems.Endomorphisms
universe u
open SubmoduleModel SubmoduleModel.Sub ValuedSpace

section Elements
variable {R : Type} [CommRing R] {M : SubmoduleModel.{u} R} {ι : Type} [Fintype ι]
theorem mapEnd_top_mul_le (f g : M.endomorphismAlgebra) : (⊤ : M.Sub ι).mapEnd (f * g) ≤ (⊤ : M.Sub ι).mapEnd f := by
  rw [mapEnd_mul]
  exact mapEnd_mono f le_top
end Elements
end LinearSystems.Endomorphisms
end

end RationalAbcReading.LocalGeometry
