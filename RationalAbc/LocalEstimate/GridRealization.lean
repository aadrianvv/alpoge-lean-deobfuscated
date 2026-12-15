import RationalAbc.LocalEstimate.GridTensor
import RationalAbc.LocalEstimate.RescaleValuedSpace

/-!
# A scaled subspace of tuples and the projections on a grid

P.M08625 models an admissible subspace A of κ-tuples as a new space
with rescaled length. First take A modulo zero. Its elements have
unique representatives in A. An operator preserving A therefore
descends to this new space, and the lifted copy of S consists of
representatives whose coordinates all lie in S.

For positive scale c, the length of that copy is c times the length of
S^κ ∩ A. Projecting to any set of coordinates whose full coordinate
subspace lies in A gives a lower bound. Dropping A gives an upper bound.

P.M32697 tests a vector for membership in a sum of grid components.
The selected projector must fix the vector. It suffices for all excluded
components to annihilate it. This gives a test on the blocks of an
operator that should carry one grid space into another.
-/

noncomputable section

namespace RationalAbcReading.LocalGeometry

-- Project 11 · P.M08625
section
open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
namespace LinearSystems.Coordinates.GaussianGrid.GridRealization
open ValuedSpace SubmoduleModel

variable {K : Type} [Field K] {M : ValuedSpace.{0} K} {κ : Type} [Fintype κ]

structure ScaledSubspace (A : M.Sub κ) (c : ℝ) where
  N : ValuedSpace.{0} K
  rep : N.toSubmoduleModel.W →ₗ[K] (κ → M.toSubmoduleModel.W)
  inj : Function.Injective rep
  rep_mem : ∀ y, rep y ∈ A.1
  lift : M.Sub Unit → N.Sub Unit
  mem_lift : ∀ S y, y ∈ (lift S).1 ↔ ∀ k, (fun _ : Unit => rep (y ()) k) ∈ S.1
  length_lift : ∀ S, subspaceLength (lift S) = c * subspaceLength (S.pow κ ⊓ A)
  op : ∀ t : Matrix κ κ M.toSubmoduleModel.endomorphismAlgebra, A.mapEndMatrix t ≤ A → ∃ g : N.toSubmoduleModel.endomorphismAlgebra, ∀ y, rep (g.1 y) = endMatrixAction t (rep y)

section Construction
variable (A : M.Sub κ)

abbrev quotientByBottom : ValuedSpace.{0} K := M.toStrictMeasuredSystem.subquotientModel A ⊥ bot_le (rel_ne_top _ _)

def representative : (quotientByBottom A).toSubmoduleModel.W →ₗ[K] (κ → M.toSubmoduleModel.W) :=
  ((⊥ : M.Sub κ).1.comap A.1.subtype).liftQ A.1.subtype fun _ hx => hx

theorem exists_representative (y : (quotientByBottom A).toSubmoduleModel.W) : ∃ x : A.1, Submodule.Quotient.mk x = y :=
  Submodule.Quotient.mk_surjective _ y

theorem representative_injective : Function.Injective (representative A) := fun y y' e => by
  obtain ⟨x, rfl⟩ := exists_representative A y
  obtain ⟨x', rfl⟩ := exists_representative A y'
  exact congrArg _ (Subtype.ext e)

def tracePower (S : M.Sub Unit) : (quotientByBottom A).Sub Unit := StrictMeasuredSystem.traceSubspace bot_le (rel_ne_top _ _) ((S.pow κ).rowProductSubmodule Unit)

theorem lift_tracePower (S : M.Sub Unit) : StrictMeasuredSystem.lift (tracePower A S) = (S.pow κ ⊓ A).rowProductSubmodule Unit := by
  have bot : (⊥ : M.Sub κ).rowProductSubmodule Unit ≤ (S.pow κ).rowProductSubmodule Unit ⊓ A.rowProductSubmodule Unit := fun x hx =>
    ⟨Sub.mem_rowProductSubmodule_iff.2 fun i => (bot_le : ⊥ ≤ S.pow κ) (Sub.mem_rowProductSubmodule_iff.1 hx i),
      Sub.mem_rowProductSubmodule_iff.2 fun i => (bot_le : ⊥ ≤ A) (Sub.mem_rowProductSubmodule_iff.1 hx i)⟩
  rw [tracePower, StrictMeasuredSystem.lift_traceSubspace, sup_eq_left.2 bot]
  exact Sub.ext fun x => by simp only [Sub.val_inf, Submodule.mem_inf, Sub.mem_rowProductSubmodule_iff, forall_and]

theorem mem_tracePower (S : M.Sub Unit) (y : Unit → (quotientByBottom A).toSubmoduleModel.W) :
    y ∈ (tracePower A S).1 ↔ ∀ k, (fun _ : Unit => representative A (y ()) k) ∈ S.1 := by
  obtain ⟨x, hx⟩ := exists_representative A (y ())
  obtain rfl : (fun _ => Submodule.Quotient.mk x) = y := funext fun _ => hx
  have above : (fun _ => Submodule.Quotient.mk x) ∈ (tracePower A S).1 ↔
      (fun q : Unit × κ => x.1 q.2) ∈ (StrictMeasuredSystem.lift (tracePower A S)).1 := ⟨fun h => ⟨fun _ => x.2, h⟩, fun h => h.2⟩
  refine above.trans ?_
  rw [lift_tracePower, Sub.mem_rowProductSubmodule_iff]
  exact ⟨fun h => Sub.mem_pow_iff.1 (h ()).1, fun h _ => ⟨Sub.mem_pow_iff.2 h, x.2⟩⟩

theorem length_tracePower (S : M.Sub Unit) : subspaceLength (tracePower A S) = subspaceLength (S.pow κ ⊓ A) := by
  rw [StrictMeasuredSystem.length_eq_rel_lift, lift_tracePower, M.rel_rowProductSubmodule, subspaceLength]
  simp

theorem representative_descend_matrix (t : Matrix κ κ M.toSubmoduleModel.endomorphismAlgebra) (ht : A.mapEndMatrix t ≤ A) :
    ∃ g : (quotientByBottom A).toSubmoduleModel.endomorphismAlgebra, ∀ y, representative A (g.1 y) = endMatrixAction t (representative A y) := by
  have bot : (⊥ : M.Sub κ).mapEndMatrix t ≤ ⊥ := (Submodule.map_bot (endMatrixAction t)).le
  obtain ⟨g, hg⟩ := descend_matrix bot_le t ht bot
  refine ⟨g, fun y => ?_⟩
  obtain ⟨x, rfl⟩ := exists_representative A y
  exact congrArg (representative A) (hg x)

theorem exists_scaledSubspace (c : ℝ≥0) (hc : c ≠ 0) : Nonempty (ScaledSubspace A c) :=
  ⟨{ N := (quotientByBottom A).rescale c hc
     rep := representative A
     inj := representative_injective A
     rep_mem y := by
       obtain ⟨x, rfl⟩ := exists_representative A y
       exact x.2
     lift := tracePower A
     mem_lift := mem_tracePower A
     length_lift S := (length_rescale _ c hc _).trans (congrArg _ (length_tracePower A S))
     op := representative_descend_matrix A }⟩
end Construction

namespace ScaledSubspace
variable {A : M.Sub κ} {c : ℝ} (Z : ScaledSubspace A c)

theorem lift_inf (S S' : M.Sub Unit) : Z.lift (S ⊓ S') = Z.lift S ⊓ Z.lift S' :=
  Sub.ext fun y => by simp only [Sub.val_inf, Submodule.mem_inf, Z.mem_lift, forall_and]

theorem lift_top : Z.lift ⊤ = ⊤ := top_unique fun y _ => (Z.mem_lift ⊤ y).2 fun _ => trivial

theorem operator_ext {g g' : Z.N.toSubmoduleModel.endomorphismAlgebra} (h : ∀ y, Z.rep (g.1 y) = Z.rep (g'.1 y)) : g = g' :=
  Subtype.ext (LinearMap.ext fun y => Z.inj (h y))

theorem length_lift_upper (hc : 0 ≤ c) (S : M.Sub Unit) : subspaceLength (Z.lift S) ≤ c * (Fintype.card κ * subspaceLength S) := by
  rw [Z.length_lift, ← length_pow]
  exact mul_le_mul_of_nonneg_left (length_strictMono.monotone inf_le_left) hc

theorem length_lift_lower (hc : 0 ≤ c) {ι : Type} [Fintype ι] {f : ι → κ} (hf : Function.Injective f)
    (hA : ∀ x, (∀ k, k ∉ Set.range f → x k = 0) → x ∈ A.1) (S : M.Sub Unit) :
    c * (Fintype.card ι * subspaceLength S) ≤ subspaceLength (Z.lift S) := by
  have hSelected : S.pow ι ≤ (S.pow κ ⊓ A).map (selectionMatrix K f) := fun x hx => by
    refine Sub.mem_map_reindex.2 ⟨Function.extend f x 0, ⟨Sub.mem_pow_iff.2 fun k => ?_, hA _ fun k hk => ?_⟩,
      Function.extend_comp hf x 0⟩
    · by_cases hk : ∃ i, f i = k
      · obtain ⟨i, rfl⟩ := hk
        rw [hf.extend_apply]
        exact Sub.mem_pow_iff.1 hx i
      · rw [Function.extend_apply' _ _ _ hk]
        exact S.1.zero_mem
    · exact Function.extend_apply' _ _ _ hk
  rw [Z.length_lift, ← length_pow]
  exact mul_le_mul_of_nonneg_left ((length_strictMono.monotone hSelected).trans (length_map_le _ _)) hc
end ScaledSubspace

end LinearSystems.Coordinates.GaussianGrid.GridRealization
end

-- Project 11 · P.M32697
section
open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
namespace LinearSystems.Coordinates.GaussianGrid.GridRealization
open ValuedSpace SubmoduleModel

variable {K : Type} [Field K] {M : ValuedSpace.{0} K} {ι : Type} (G : GridProjections M ι)

theorem projectGrid_apply_twice (s s' : Set ι) (v : M.toSubmoduleModel.W) : (G.projectGrid s).1 ((G.projectGrid s').1 v) = (G.projectGrid (s ∩ s')).1 v :=
  LinearMap.congr_fun (congrArg Subtype.val (G.projectGrid_mul s s')) v

theorem mem_gridSpace_iff {s : Set ι} {v : M.toSubmoduleModel.W} : (fun _ : Unit => v) ∈ (G.gridSpace s).1 ↔ (G.projectGrid s).1 v = v := by
  refine ⟨fun ⟨u, _, e⟩ => ?_, fun h => ⟨fun _ => v, trivial, funext fun _ => h⟩⟩
  have e : (G.projectGrid s).1 (u ()) = v := congrFun e ()
  rw [← e, projectGrid_apply_twice, Set.inter_self]

theorem projectGrid_mem (s : Set ι) (v : M.toSubmoduleModel.W) : (fun _ : Unit => (G.projectGrid s).1 v) ∈ (G.gridSpace s).1 :=
  ⟨fun _ => v, trivial, rfl⟩

theorem projectGrid_empty : G.projectGrid ∅ = 0 := by simp [GridProjections.projectGrid]

theorem mem_gridSpace_of_vanishes {s : Set ι} {v : M.toSubmoduleModel.W} (h : ∀ i, i ∉ s → (G.π i).1 v = 0) :
    (fun _ : Unit => v) ∈ (G.gridSpace s).1 := by
  have split : G.projectGrid s + G.projectGrid sᶜ = 1 := by rw [← G.projectGrid_union disjoint_compl_right, Set.union_compl_self, G.projectGrid_univ]
  have off : (G.projectGrid sᶜ).1 v = 0 := by
    rw [GridProjections.projectGrid, Finsupp.sum, AddSubmonoidClass.coe_finsetSum, LinearMap.sum_apply]
    refine Finset.sum_eq_zero fun i _ => ?_
    split_ifs with hi
    exacts [h i hi, rfl]
  have sum : (G.projectGrid s).1 v + (G.projectGrid sᶜ).1 v = v := LinearMap.congr_fun (congrArg Subtype.val split) v
  rwa [off, add_zero, ← mem_gridSpace_iff] at sum

theorem map_mem_gridSpace_of_blocks {s s' : Set ι} {f : M.toSubmoduleModel.endomorphismAlgebra} (hf : ∀ i ∈ s, ∀ i', i' ∉ s' → G.π i' * f * G.π i = 0)
    {v : M.toSubmoduleModel.W} (hv : (fun _ : Unit => v) ∈ (G.gridSpace s).1) : (fun _ : Unit => f.1 v) ∈ (G.gridSpace s').1 := by
  refine G.mapEnd_gridSpace_le (f := f) (fun i hi => ?_) ⟨_, hv, rfl⟩
  rintro _ ⟨_, ⟨u, -, rfl⟩, rfl⟩
  refine mem_gridSpace_of_vanishes G (v := f.1 ((G.projectGrid {i}).1 (u ()))) fun i' hi' => ?_
  rw [G.projectGrid_singleton]
  exact LinearMap.congr_fun (congrArg Subtype.val (hf i hi i' hi')) (u ())

theorem sum_projectGrid_fibers {δ : Type} (φ : ι → δ) {D : Finset δ} (hD : ∀ i ∈ G.π.support, φ i ∈ D) :
    ∑ d ∈ D, G.projectGrid {i | φ i = d} = 1 := by
  classical
  rw [← G.total]
  simp only [GridProjections.projectGrid, Finsupp.sum, Set.mem_ofPred_eq]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Finset.sum_eq_single (φ i) (fun d _ hd => ite_eq_right hd.symm) fun h => absurd (hD i hi) h, ite_eq_left rfl]

theorem projectGrid_eq_zero {s : Set ι} (h : ∀ i ∈ G.π.support, i ∉ s) : G.projectGrid s = 0 :=
  Finset.sum_eq_zero fun i hi => ite_eq_right (h i hi)

end LinearSystems.Coordinates.GaussianGrid.GridRealization
end

end RationalAbcReading.LocalGeometry

end
