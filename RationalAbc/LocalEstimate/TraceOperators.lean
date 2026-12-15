import RationalAbc.LocalEstimate.QuotientRepresentatives

/-!
# Which operators descend to the subquotient?

Project 11, P.M10939. Reading of Alpöge–Anonymous–Claude.
An operator preserving b ≤ a induces an operator on a/b. To see
that the induced map belongs to the chosen algebra of endomorphisms,
trace its graph modulo b. The graph condition tests the two coordinates
of a pair after passing to representatives.

The relation Induces records the action on classes. Its last two
lemmas compute the image of a traced subspace and characterize the
zero operator on the quotient.
-/

noncomputable section

namespace RationalAbcReading.LocalGeometry

open scoped BigOperators
namespace LinearSystems.Coordinates.GaussianGrid.SubquotientAction
open ValuedSpace SubmoduleModel

variable {R : Type} [CommRing R]

section System
variable {M : SubmoduleModel.{0} R} {κ : Type} [Fintype κ] {A B : M.Sub κ}

theorem exists_graph_modulo (t : Matrix κ κ M.endomorphismAlgebra) (B : M.Sub κ) : ∃ X : M.Sub ((Unit ⊕ Unit) × κ), ∀ x,
    x ∈ X.1 ↔ (fun k => x (.inr (), k)) - endMatrixAction t (fun k => x (.inl (), k)) ∈ B.1 := by
  classical
  refine ⟨(B.comapEndMatrix (Matrix.fromCols (-t) 1)).comap2
    (selectionMatrix R (Sum.elim (fun k => (.inl (), k)) fun k => (.inr (), k))), fun x => Sub.mem_comap_reindex.trans ?_⟩
  refine iff_of_eq (congrArg (· ∈ B.1) (funext fun k => ?_))
  simp [endMatrixAction_apply, Fintype.sum_sum_type, Matrix.one_apply, apply_ite, ite_apply, sub_eq_neg_add]

theorem descend_matrix (hBA : B ≤ A) (t : Matrix κ κ M.endomorphismAlgebra) (hA : A.mapEndMatrix t ≤ A) (hB : B.mapEndMatrix t ≤ B) :
    ∃ g : (SubmoduleModel.subquotientModel A B hBA).endomorphismAlgebra, ∀ x : A.1,
      g.1 (Submodule.Quotient.mk x) = Submodule.Quotient.mk ⟨endMatrixAction t x.1, hA ⟨x.1, x.2, rfl⟩⟩ := by
  let g : Module.End R (SubmoduleModel.subquotientModel A B hBA).W :=
    Submodule.mapQ _ _ ((endMatrixAction t).restrict fun x hx => hA ⟨x, hx, rfl⟩) fun x hx => hB ⟨x.1, hx, rfl⟩
  obtain ⟨X, hX⟩ := exists_graph_modulo t B
  have hRows : B.rowProductSubmodule (Unit ⊕ Unit) ≤ X := fun x hx =>
    (hX x).2 (B.1.sub_mem (Sub.mem_rowProductSubmodule_iff.1 hx _) (hB ⟨_, Sub.mem_rowProductSubmodule_iff.1 hx _, rfl⟩))
  have lift : quotientEmbed (quotientOf hBA X) = X ⊓ A.rowProductSubmodule _ := by
    rw [quotientEmbed_quotientOf, sup_eq_left.2 (le_inf hRows (Subquotients.rowProduct_mono hBA))]
  refine ⟨⟨g, _, (quotientOf hBA X).2, fun y => ?_⟩, fun _ => rfl⟩
  obtain ⟨x, rfl⟩ := Representatives.exists_representatives (hBA := hBA) y
  refine (Representatives.mk_mem_iff (hBA := hBA) x).trans ?_
  rw [lift]
  refine (and_iff_left (Sub.mem_rowProductSubmodule_iff.2 fun i => (x i).2)).trans ((hX _).trans ?_)
  exact (Submodule.Quotient.eq (B.1.comap A.1.subtype) (x := x (.inr ()))
    (y := ⟨endMatrixAction t (x (.inl ())).1, hA ⟨_, (x (.inl ())).2, rfl⟩⟩)).symm
end System

variable {M : ValuedSpace.{0} R} {b a : M.Sub Unit} (h : b ≤ a)

abbrev quotientClass (x : a.1) : (M.subquotient b a h).toSubmoduleModel.W := Submodule.Quotient.mk x

theorem quotientClass_eq_zero {x : a.1} : quotientClass h x = 0 ↔ x.1 ∈ b.1 := Submodule.Quotient.mk_eq_zero _

theorem mem_traceTo_iff {S : M.Sub Unit} (hS : S ≤ a) {y : Unit → (M.subquotient b a h).toSubmoduleModel.W} :
    y ∈ (traceTo h Unit S).1 ↔ ∃ x : a.1, x.1 ∈ S.1 ∧ y = fun _ => quotientClass h x := by
  have key : ∀ x : a.1, (fun _ => quotientClass h x) ∈ (traceTo h Unit S).1 ↔ x.1 ∈ (S ⊔ b).1 := fun x => by
    refine (Representatives.mk_mem_iff (hBA := h) (S := traceTo h Unit S) fun _ => x).trans
      ((Subquotients.mem_liftFromQuotient (T := traceTo h Unit S) (x := x.1)).symm.trans ?_)
    rw [Subquotients.liftFromQuotient_traceTo, Sub.pow_unit, Sub.pow_unit, inf_eq_left.2 hS]
  constructor
  · intro hy
    obtain ⟨x, hx⟩ := Submodule.Quotient.mk_surjective _ (y ())
    obtain rfl : y = fun _ => quotientClass h x := funext fun _ => hx.symm
    obtain ⟨s, hs, z, hz, e⟩ := Submodule.mem_sup.1 ((key x).1 hy)
    refine ⟨⟨s, hS hs⟩, hs, funext fun _ => (Submodule.Quotient.eq _).2 ?_⟩
    change x.1 - s ∈ b.1
    rwa [← e, add_sub_cancel_left]
  · rintro ⟨x, hx, rfl⟩
    exact (key x).2 (Submodule.mem_sup_left hx)

def Induces (f : M.toSubmoduleModel.endomorphismAlgebra) (g : (M.subquotient b a h).toSubmoduleModel.endomorphismAlgebra) : Prop :=
  ∀ x y : a.1, (fun k => f.1 (x.1 k)) = y.1 → g.1 (quotientClass h x) = quotientClass h y

theorem exists_induced (f : M.toSubmoduleModel.endomorphismAlgebra) (ha : a.mapEnd f ≤ a) (hb : b.mapEnd f ≤ b) : ∃ g, Induces h f g := by
  have act : ∀ x : Unit → M.toSubmoduleModel.W, endMatrixAction (Matrix.of fun _ _ : Unit => f) x = fun k => f.1 (x k) := fun x => by
    funext k
    simp [endMatrixAction_apply]
  obtain ⟨g, hg⟩ := descend_matrix h (Matrix.of fun _ _ : Unit => f)
    (by rintro _ ⟨x, hx, rfl⟩; exact act x ▸ ha ⟨x, hx, rfl⟩) (by rintro _ ⟨x, hx, rfl⟩; exact act x ▸ hb ⟨x, hx, rfl⟩)
  exact ⟨g, fun x y e => (hg x).trans (congrArg (quotientClass h) (Subtype.ext ((act x.1).trans e)))⟩

theorem ext_on_classes {g g' : (M.subquotient b a h).toSubmoduleModel.endomorphismAlgebra} (e : ∀ x, g.1 (quotientClass h x) = g'.1 (quotientClass h x)) : g = g' :=
  Subtype.ext (LinearMap.ext fun y => by
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ y
    exact e x)

theorem induces_scalar (r : R) : Induces h (algebraMap R _ r) (algebraMap R _ r) := fun x y e => by
  obtain rfl : r • x = y := Subtype.ext e
  rfl

namespace Induces
variable {h} {f f' : M.toSubmoduleModel.endomorphismAlgebra} {g g' : (M.subquotient b a h).toSubmoduleModel.endomorphismAlgebra}

theorem apply (hg : Induces h f g) (ha : a.mapEnd f ≤ a) (x : a.1) :
    g.1 (quotientClass h x) = quotientClass h ⟨fun k => f.1 (x.1 k), ha ⟨x.1, x.2, rfl⟩⟩ := hg _ _ rfl

theorem unique (hg : Induces h f g) (hg' : Induces h f g') (ha : a.mapEnd f ≤ a) : g = g' :=
  ext_on_classes h fun x => (hg.apply ha x).trans (hg'.apply ha x).symm

theorem mul (hg : Induces h f g) (hg' : Induces h f' g') (ha' : a.mapEnd f' ≤ a) : Induces h (f * f') (g * g') :=
  fun x y e => (congrArg g.1 (hg'.apply ha' x)).trans (hg _ y e)

theorem add (hg : Induces h f g) (hg' : Induces h f' g') (ha : a.mapEnd f ≤ a) (ha' : a.mapEnd f' ≤ a) :
    Induces h (f + f') (g + g') := fun x y e => by
  obtain rfl : (⟨fun k => f.1 (x.1 k), ha ⟨x.1, x.2, rfl⟩⟩ : a.1) + ⟨fun k => f'.1 (x.1 k), ha' ⟨x.1, x.2, rfl⟩⟩ = y :=
    Subtype.ext e
  exact congrArg₂ (· + ·) (hg.apply ha x) (hg'.apply ha' x)

theorem mapEnd_traceTo (hg : Induces h f g) (ha : a.mapEnd f ≤ a) {S : M.Sub Unit} (hS : S ≤ a) :
    (traceTo h Unit S).mapEnd g = traceTo h Unit (S.mapEnd f) := by
  have hImage : S.mapEnd f ≤ a := ((Sub.gc_mapEnd_comapEnd f).monotone_l hS).trans ha
  refine le_antisymm ?_ fun y hy => ?_
  · rintro _ ⟨z, hz, rfl⟩
    obtain ⟨x, hx, rfl⟩ := (mem_traceTo_iff h hS).1 hz
    exact (mem_traceTo_iff h hImage).2 ⟨_, ⟨x.1, hx, rfl⟩, funext fun _ => hg.apply ha x⟩
  · obtain ⟨z, ⟨x, hx, e⟩, rfl⟩ := (mem_traceTo_iff h hImage).1 hy
    exact ⟨_, (mem_traceTo_iff h hS).2 ⟨⟨x, hS hx⟩, hx, rfl⟩, funext fun _ => hg ⟨x, hS hx⟩ z e⟩

theorem eq_zero_iff (hg : Induces h f g) (ha : a.mapEnd f ≤ a) : g = 0 ↔ a.mapEnd f ≤ b := by
  constructor
  · rintro rfl _ ⟨x, hx, rfl⟩
    exact (quotientClass_eq_zero h).1 (hg.apply ha ⟨x, hx⟩).symm
  · exact fun l => ext_on_classes h fun x => (hg.apply ha x).trans ((quotientClass_eq_zero h).2 (l ⟨x.1, x.2, rfl⟩))
end Induces

end LinearSystems.Coordinates.GaussianGrid.SubquotientAction

end RationalAbcReading.LocalGeometry
