import RationalAbc.LocalEstimate.TraceLength
import RationalAbc.LocalEstimate.RelativeSpace
import RationalAbc.LocalEstimate.ValuedSubspaces

/-!
# Relative lengths on two blocks and on a stack

Project 11, readings of Alpöge–Anonymous–Claude. The earlier trace
modules already supply the one-block formulas and the reindexing
equivalences. Here the two projections split the relative length of
a block sum into its contributions from the two summands. Passing to
a matrix image can decrease the distance between subspaces. The
distance between their intersections with the kernel accounts for
at most that decrease.

Tensoring a matrix with an identity gives the same action in every
column. Adding a singleton coordinate lets the stack of columns be
used in the subquotient construction without changing relative length.
-/

noncomputable section

namespace RationalAbcReading.LocalGeometry

open LinearSystems.Coordinates.GaussianGrid LinearSystems.Coordinates.WittCoordinates

open LinearSystems.Coordinates (LatticeExpression)

-- Project 11 · P.M87874 · lines 7–16, 45–69, 77–93
section
open scoped ENNReal
namespace LinearSystems
universe u

namespace MeasuredSystem
variable {R : Type} [CommRing R] (M : MeasuredSystem.{u} R) {ι κ : Type} [Fintype ι] [Fintype κ]
open SubmoduleModel SubmoduleModel.Sub

theorem rel_blockSum (A B : M.toSubmoduleModel.Sub ι) (A' B' : M.toSubmoduleModel.Sub κ) :
    M.rel (A.blockSum A') (B.blockSum B') = M.rel A B + M.rel A' B' := by
  have hl : ∀ (X : M.toSubmoduleModel.Sub ι) (X' : M.toSubmoduleModel.Sub κ), (X.blockSum X').map (coordinateMatrix R Sum.inl) = X := fun X X' =>
    ext2 fun y => by
      simp only [mem_map2, mem_prod, coordinateMatrix_action]
      exact ⟨fun ⟨x, hx, e⟩ => e ▸ hx.1, fun hy => ⟨Sum.elim y 0, ⟨hy, X'.1.zero_mem⟩, rfl⟩⟩
  have hr : ∀ (X : M.toSubmoduleModel.Sub ι) (X' : M.toSubmoduleModel.Sub κ), (X.blockSum X').map (coordinateMatrix R Sum.inr) = X' := fun X X' =>
    ext2 fun y => by
      simp only [mem_map2, mem_prod, coordinateMatrix_action]
      exact ⟨fun ⟨x, hx, e⟩ => e ▸ hx.2, fun hy => ⟨Sum.elim 0 y, ⟨X.1.zero_mem, hy⟩, rfl⟩⟩
  have h₁ : M.rel (A.blockSum A') ((A ⊓ B).blockSum A') = M.rel A B := by
    rw [← hl A A', rel_map_eq_rel_comap, hl]
    refine M.rel_eq_of_inf_eq (ext2 fun x => ?_)
    simp only [mem_inf2, mem_prod, mem_comap2, coordinateMatrix_action]
    tauto
  have h₂ : M.rel ((A ⊓ B).blockSum A') ((A ⊓ B).blockSum (A' ⊓ B')) = M.rel A' B' := by
    rw [← hr (A ⊓ B) A', rel_map_eq_rel_comap, hr]
    refine M.rel_eq_of_inf_eq (ext2 fun x => ?_)
    simp only [mem_inf2, mem_prod, mem_comap2, coordinateMatrix_action]
    tauto
  rw [← M.rel_inf_right_eq, prod_inf_prod, M.rel_add (prod_mono2 le_rfl inf_le_left) (prod_mono2 inf_le_left le_rfl), h₁, h₂]
end MeasuredSystem

namespace ValuedSpace
variable {R : Type} [CommRing R] {M : ValuedSpace.{u} R} {ι κ : Type} [Fintype ι] [Fintype κ]
theorem distance_of_ge {A B : M.Sub ι} (h : B ≤ A) : ValuedLattice.latticeDistance A B = subspaceLength A - subspaceLength B := by
  rw [ValuedLattice.latticeDistance, sup_eq_left.2 h, inf_eq_right.2 h, val_eq_dim, val_eq_dim]
theorem distance_map_add_kernel_le (t : Matrix κ ι R) (A B : M.Sub ι) :
    ValuedLattice.latticeDistance (A.map t : M.Sub κ) (B.map t) + ValuedLattice.latticeDistance (A ⊓ SubmoduleModel.Sub.comap2 t ⊥) (B ⊓ SubmoduleModel.Sub.comap2 t ⊥) ≤
      ValuedLattice.latticeDistance A B := by
  simp only [ValuedLattice.latticeDistance, val_eq_dim]
  have h₁ := length_eq_map_add_kernel t (A ⊔ B)
  have h₂ := length_eq_map_add_kernel t (A ⊓ B)
  have h₃ := length_mono (M := M) (SubmoduleModel.Sub.map_inf_le2 t A B)
  have h₄ : subspaceLength (A ⊓ SubmoduleModel.Sub.comap2 t ⊥ ⊔ B ⊓ SubmoduleModel.Sub.comap2 t ⊥) ≤ subspaceLength ((A ⊔ B) ⊓ SubmoduleModel.Sub.comap2 t ⊥) :=
    length_mono (sup_le (inf_le_inf_right _ le_sup_left) (inf_le_inf_right _ le_sup_right))
  rw [SubmoduleModel.Sub.map_sup2] at h₁
  rw [← inf_inf_distrib_right]
  linarith
end ValuedSpace

end LinearSystems
end

-- Project 11 · P.M31633 · lines 8–39, 43–44, 78–79, 82–85, 88–110, 115–116, 123–128, 134
section
open scoped NNReal ENNReal BigOperators
namespace LinearSystems.Subquotients
universe u
open SubmoduleModel SubmoduleModel.Sub
variable {R : Type} [CommRing R] {M : SubmoduleModel.{u} R} {ι ι' κ J : Type} [Fintype ι] [Fintype ι'] [Fintype κ] [Fintype J]

open Classical in
abbrev tensorIdentity (κ : Type) (t : Matrix ι' ι R) : Matrix (ι' × κ) (ι × κ) R :=
  Matrix.kroneckerMap (· * ·) t (1 : Matrix κ κ R)

omit [Fintype ι'] in
theorem matrixAction_tensorIdentity (t : Matrix ι' ι R) (x : ι × κ → M.W) :
    matrixAction M.W (tensorIdentity κ t) x = fun p => matrixAction M.W t (fun i => x (i, p.2)) p.1 := by
  classical
  funext p
  simp [matrixAction_apply, Fintype.sum_prod_type, Matrix.one_apply]

theorem map_tensorIdentity_stack (t : Matrix ι' ι R) (Y : J → M.Sub ι) :
    (Sub.stack Y).map (tensorIdentity J t) = Sub.stack fun j => (Y j).map t := by
  refine Sub.ext fun y => ⟨?_, fun hy => ?_⟩
  · rintro ⟨x, hx, rfl⟩
    exact mem_pi.2 fun j => ⟨_, mem_pi.1 hx j, by rw [matrixAction_tensorIdentity]⟩
  · choose x hx e using fun j => mem_map2.1 (mem_pi.1 hy j)
    refine ⟨fun p => x p.2 p.1, mem_pi.2 hx, ?_⟩
    rw [matrixAction_tensorIdentity]
    exact funext fun p => congrFun (e p.2) p.1

theorem comap_tensorIdentity_stack (t : Matrix ι' ι R) (Y : J → M.Sub ι') :
    (Sub.stack Y).comap2 (tensorIdentity J t) = Sub.stack fun j => (Y j).comap2 t :=
  Sub.ext fun x => by simp only [mem_comap2, mem_pi, matrixAction_tensorIdentity]

theorem pow_sum (U : M.Sub Unit) : U.pow (ι ⊕ κ) = (U.pow ι).blockSum (U.pow κ) :=
  Sub.ext fun x => by simp only [mem_pow_iff, mem_prod, Sum.forall]
theorem up_eq_stack (A : M.Sub ι) : up ι A = Sub.stack fun _ : Unit => A :=
  Sub.ext fun _ => mem_up.trans ⟨fun h => mem_pi.2 fun _ => h, fun h => mem_pi.1 h ()⟩
theorem up_map (t : Matrix ι' ι R) (A : M.Sub ι) : up ι' (A.map t) = (up ι A).map (tensorIdentity Unit t) := by
  rw [up_eq_stack, up_eq_stack, map_tensorIdentity_stack]
theorem up_comap (t : Matrix ι' ι R) (A : M.Sub ι') : up ι (A.comap2 t) = (up ι' A).comap2 (tensorIdentity Unit t) := by
  rw [up_eq_stack, up_eq_stack, comap_tensorIdentity_stack]
def stackWithUnit (Y : J → M.Sub ι) : M.Sub (ι × Unit × J) := reindex ((Equiv.refl ι).prodCongr (Equiv.punitProd J).symm) (Sub.stack Y)
theorem mem_stackWithUnit {Y : J → M.Sub ι} {x} : x ∈ (stackWithUnit Y).1 ↔ ∀ j, (fun i => x (i, (), j)) ∈ (Y j).1 := mem_reindex.trans mem_pi
theorem stackWithUnit_mono {Y Z : J → M.Sub ι} (h : ∀ j, Y j ≤ Z j) : stackWithUnit Y ≤ stackWithUnit Z := (reindex _).monotone (pi_mono h)
theorem stackWithUnit_pow (U : J → M.Sub Unit) : (stackWithUnit fun j => (U j).pow ι) = (Sub.stack U).rowProductSubmodule ι :=
  Sub.ext fun x => by
    simp only [mem_stackWithUnit, mem_pow_iff, mem_rowProductSubmodule_iff, mem_pi]
    exact forall_comm
theorem rel_stackWithUnit (N : MeasuredSystem.{u} R) (Y Z : J → N.toSubmoduleModel.Sub ι) : N.rel (stackWithUnit Y) (stackWithUnit Z) = ∑ j, N.rel (Y j) (Z j) := by
  rw [stackWithUnit, stackWithUnit, rel_reindex, N.rel_stack]
theorem map_stackWithUnit_le (t : Matrix ι' ι R) (Y : J → M.Sub ι) :
    (stackWithUnit Y).map (tensorIdentity (Unit × J) t) ≤ stackWithUnit fun j => (Y j).map t := by
  rintro _ ⟨x, hx, rfl⟩
  exact mem_stackWithUnit.2 fun j => ⟨_, mem_stackWithUnit.1 hx j, by rw [matrixAction_tensorIdentity]⟩

theorem map_clip_le (t : Matrix ι' ι R) (S : M.Sub ι) (a b : M.Sub Unit) :
    (S ⊓ a.pow ι ⊔ b.pow ι).map t ≤ S.map t ⊓ a.pow ι' ⊔ b.pow ι' := by
  rw [Sub.map_sup2]
  exact sup_le_sup ((map_inf_le2 t _ _).trans (inf_le_inf_left _ (map_pow_le t a))) (map_pow_le t b)

theorem clip_blockSum (S : M.Sub ι) (T : M.Sub κ) (a b : M.Sub Unit) : S.blockSum T ⊓ a.pow _ ⊔ b.pow _ =
    (S ⊓ a.pow ι ⊔ b.pow ι).blockSum (T ⊓ a.pow κ ⊔ b.pow κ) := by
  rw [pow_sum, pow_sum, prod_inf_prod, prod_sup]

section SubmoduleSequence
variable {A B : M.Sub κ} {hBA : B ≤ A}
theorem mem_quotientEmbed_blockSum {S : (SubmoduleModel.subquotientModel A B hBA).Sub ι} {T : (SubmoduleModel.subquotientModel A B hBA).Sub ι'} {x} :
    x ∈ (quotientEmbed (S.blockSum T)).1 ↔
      (fun p => x (.inl p.1, p.2)) ∈ (quotientEmbed S).1 ∧ (fun p => x (.inr p.1, p.2)) ∈ (quotientEmbed T).1 :=
  ⟨fun ⟨h, l, r⟩ => ⟨⟨fun i => h (.inl i), l⟩, fun i => h (.inr i), r⟩,
    fun ⟨⟨h, l⟩, h', r⟩ => ⟨Sum.rec h h', l, r⟩⟩
end SubmoduleSequence
end LinearSystems.Subquotients
end

end RationalAbcReading.LocalGeometry
