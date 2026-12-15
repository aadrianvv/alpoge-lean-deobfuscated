import RationalAbc.LocalEstimate.RelativeModel

/-!
# Splitting the kernel over disjoint grid regions

Reading of Alpöge–Anonymous–Claude, project 11, P.M32817.
When f πᵢ = π_{φ(i)} f at every index, the kernel of f is stable
under every grid projection. Intersect the kernel with a disjoint
union of grid regions, project onto its separate pieces, then use
modularity of length. This gives a sum over the regions.

The short private projection lemmas are repeated from RelativeModel so
the finite-union argument can use them without changing their visibility.
-/

noncomputable section

namespace RationalAbcReading.LocalGeometry

open LinearSystems.Coordinates.GaussianGrid LinearSystems.Coordinates.WittCoordinates

open LinearSystems.Coordinates (LatticeExpression)

-- Project 11 · P.M32817 · lines 9–16, 23–24, 30–31, 57–72, 98–124
section
open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
namespace LinearSystems.Coordinates.GaussianGrid
open ValuedSpace SubmoduleModel

variable {K : Type} [Field K] {M : ValuedSpace.{0} K}

namespace GridProjections
variable {ι : Type} (G : GridProjections M ι)
open Classical in
private theorem projectGrid_eq_sum (s : Set ι) : G.projectGrid s = ∑ i ∈ G.π.support, if i ∈ s then G.π i else 0 := rfl
private theorem projectGrid_apply_twice (s s' : Set ι) (w : M.toSubmoduleModel.W) : (G.projectGrid s).1 ((G.projectGrid s').1 w) = (G.projectGrid (s ∩ s')).1 w :=
  LinearMap.congr_fun (congrArg Subtype.val (G.projectGrid_mul s s')) w
private theorem mem_gridSpace_iff {s : Set ι} {x : Unit → M.toSubmoduleModel.W} : x ∈ (G.gridSpace s).1 ↔ (G.projectGrid s).1 (x ()) = x () := by
  refine ⟨?_, fun h => ⟨x, trivial, funext fun _ => h⟩⟩
  rintro ⟨y, -, rfl⟩
  exact (G.projectGrid_apply_twice s s _).trans (by rw [Set.inter_self]; rfl)
private theorem mapEnd_projectGrid_le {s : Set ι} {A S : M.Sub Unit} (h : ∀ i ∈ s, A.mapEnd (G.π i) ≤ S) :
    A.mapEnd (G.projectGrid s) ≤ S := by
  classical
  rw [projectGrid_eq_sum]
  refine Finset.sum_induction _ (fun f => A.mapEnd f ≤ S)
    (fun f g hf hg => (Sub.mapEnd_add_le f g A).trans (sup_le hf hg)) ((Sub.mapEnd_zero A).trans_le bot_le)
    fun i _ => ?_
  split_ifs with hi
  · exact h i hi
  · exact (Sub.mapEnd_zero A).trans_le bot_le
theorem stable_kernel_of_shift {f : M.toSubmoduleModel.endomorphismAlgebra} {φ : ι → ι} (h : ∀ i, f * G.π i = G.π (φ i) * f) :
    G.IsGridStable (Sub.comapEnd f ⊥) := fun i => by
  rw [← Sub.gc_mapEnd_comapEnd f, ← Sub.mapEnd_mul, h i, Sub.mapEnd_mul]
  exact ((Sub.gc_mapEnd_comapEnd _).monotone_l ((Sub.gc_mapEnd_comapEnd f).l_u_le ⊥)).trans (Sub.gc_mapEnd_comapEnd _).l_bot.le
private theorem IsGridStable.inf_gridSpace_union {G : GridProjections M ι} {S : M.Sub Unit} (h : G.IsGridStable S) {s s' : Set ι}
    (hs : Disjoint s s') : S ⊓ G.gridSpace (s ∪ s') = S ⊓ G.gridSpace s ⊔ S ⊓ G.gridSpace s' := by
  refine le_antisymm (fun x hx => ?_) (sup_le (inf_le_inf_left _ (G.gridSpace_mono fun _ hi _ => .inl hi))
    (inf_le_inf_left _ (G.gridSpace_mono fun _ hi _ => .inr hi)))
  have part : ∀ u, (fun k => (G.projectGrid u).1 (x k)) ∈ (S ⊓ G.gridSpace u).1 := fun u =>
    ⟨G.mapEnd_projectGrid_le (fun i _ => h i) ⟨x, hx.1, rfl⟩, x, trivial, rfl⟩
  have e := G.mem_gridSpace_iff.1 hx.2
  rw [G.projectGrid_union hs] at e
  exact Submodule.mem_sup.2 ⟨_, part s, _, part s', funext fun _ => e⟩
private theorem IsGridStable.length_inf_gridSpace_union {G : GridProjections M ι} {S : M.Sub Unit} (h : G.IsGridStable S) {s s' : Set ι}
    (hs : Disjoint s s') : subspaceLength (S ⊓ G.gridSpace (s ∪ s')) = subspaceLength (S ⊓ G.gridSpace s) + subspaceLength (S ⊓ G.gridSpace s') := by
  rw [← length_modular, ← h.inf_gridSpace_union hs, ← inf_inf_distrib_left, ← gridSpace_inter, hs.inter_eq, gridSpace_empty, inf_bot_eq,
    dim_bot, add_zero]
theorem IsGridStable.length_inf_gridSpace_biUnion {G : GridProjections M ι} {S : M.Sub Unit} (h : G.IsGridStable S) {κ : Type} (t : Finset κ) (s : κ → Set ι)
    (hs : (t : Set κ).PairwiseDisjoint s) : subspaceLength (S ⊓ G.gridSpace (⋃ k ∈ t, s k)) = ∑ k ∈ t, subspaceLength (S ⊓ G.gridSpace (s k)) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp [gridSpace_empty, dim_bot]
  | insert k t hk ih =>
    have hDisjoint : Disjoint (s k) (⋃ j ∈ t, s j) := Set.disjoint_iUnion₂_right.2 fun j hj =>
      hs (by simp) (by simp [hj]) (ne_of_mem_of_not_mem hj hk).symm
    rw [Finset.set_biUnion_insert, h.length_inf_gridSpace_union hDisjoint, Finset.sum_insert hk, ih (hs.subset (by simp))]
end GridProjections
end LinearSystems.Coordinates.GaussianGrid
end

end RationalAbcReading.LocalGeometry
