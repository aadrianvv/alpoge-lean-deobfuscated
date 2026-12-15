import RationalAbc.LocalEstimate.PointedCoefficients
import RationalAbc.LocalEstimate.RelativeShifts

/-!
# Testing operators by source and target blocks

Project 11, P.M83421. Reading of Alpöge–Anonymous–Claude.
Suppose f times the source projector at i equals the target projector
at φ(i) times f. A further projection onto a set containing the shifted
indices leaves the restricted action unchanged. If that set misses all
the shifted indices, the restricted action becomes zero.

The final submodules let these tests pass from individual operators
to linear combinations.
-/

noncomputable section

namespace RationalAbcReading.LocalGeometry

namespace LinearSystems.Coordinates.GaussianGrid.ShiftLemmas
open ValuedSpace SubmoduleModel

variable {K : Type} [Field K] {M : ValuedSpace.{0} K} {ι : Type} (G : GridProjections M ι)

theorem project_empty : G.projectGrid ∅ = 0 := by simp [GridProjections.projectGrid]

theorem project_mul_of_mem {s : Set ι} {i : ι} (h : i ∈ s) : G.projectGrid s * G.π i = G.π i := by
  rw [← G.projectGrid_singleton, G.projectGrid_mul, Set.inter_eq_right.2 (Set.singleton_subset_iff.2 h)]

theorem project_mul_of_notMem {s : Set ι} {i : ι} (h : i ∉ s) : G.projectGrid s * G.π i = 0 := by
  rw [← G.projectGrid_singleton, G.projectGrid_mul, Set.inter_singleton_eq_empty.2 h, project_empty G]

theorem mul_project_congr {f g : M.toSubmoduleModel.endomorphismAlgebra} {s : Set ι} (h : ∀ i ∈ s, f * G.π i = g * G.π i) :
    f * G.projectGrid s = g * G.projectGrid s := by
  simp only [GridProjections.projectGrid, Finsupp.sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  split_ifs with hi
  · exact h i hi
  · rw [mul_zero, mul_zero]

theorem zero_of_zero_blocks {f : M.toSubmoduleModel.endomorphismAlgebra} (h : ∀ i, f * G.π i = 0) : f = 0 := by
  rw [← mul_one f, ← G.projectGrid_univ, mul_project_congr G (g := 0) fun i _ => by rw [h, zero_mul], zero_mul]

section shift
variable {f : M.toSubmoduleModel.endomorphismAlgebra} {φ : ι → ι} (h : ∀ i, f * G.π i = G.π (φ i) * f) {s s' : Set ι}
include h

theorem shift_block (i : ι) : f * G.π i = G.π (φ i) * f * G.π i := by
  rw [← h, mul_assoc, G.idem]

theorem project_mul_of_mapsTo (hs : ∀ i ∈ s, φ i ∈ s') : G.projectGrid s' * f * G.projectGrid s = f * G.projectGrid s :=
  mul_project_congr G fun i hi => by rw [mul_assoc, h, ← mul_assoc, project_mul_of_mem G (hs i hi)]

theorem project_mul_of_disjoint (hs : ∀ i ∈ s, φ i ∉ s') : G.projectGrid s' * f * G.projectGrid s = 0 := by
  rw [mul_project_congr G (g := 0) fun i hi => by
    rw [mul_assoc, h, ← mul_assoc, project_mul_of_notMem G (hs i hi), zero_mul, zero_mul], zero_mul]

theorem image_le_of_mapsTo (hs : ∀ i ∈ s, φ i ∈ s') : (G.gridSpace s).mapEnd f ≤ G.gridSpace s' :=
  (G.mapEnd_gridSpace_le_image (shift_block G h) s).trans (G.gridSpace_mono fun _ ⟨i, hi, e⟩ _ => e ▸ hs i hi)

end shift

def mapsToSubmodule (A B : M.Sub Unit) : Submodule K M.toSubmoduleModel.endomorphismAlgebra where
  carrier := {f | A.mapEnd f ≤ B}
  add_mem' {f g} hf hg := (Sub.mapEnd_add_le f g A).trans (sup_le hf hg)
  zero_mem' := (Sub.mapEnd_zero A).trans_le bot_le
  smul_mem' c f hf := (Sub.mapEnd_smul_le c f A).trans hf

def zeroBlock (e' e : M.toSubmoduleModel.endomorphismAlgebra) : Submodule K M.toSubmoduleModel.endomorphismAlgebra where
  carrier := {f | e' * f * e = 0}
  add_mem' {f g} (hf : _ = _) (hg : _ = _) := show _ = _ by rw [mul_add, add_mul, hf, hg, add_zero]
  zero_mem' := show _ = _ by rw [mul_zero, zero_mul]
  smul_mem' c f (hf : _ = _) := show _ = _ by rw [mul_smul_comm, smul_mul_assoc, hf, smul_zero]

theorem mem_zeroBlock {e' e f : M.toSubmoduleModel.endomorphismAlgebra} : f ∈ zeroBlock e' e ↔ e' * f * e = 0 := .rfl

end LinearSystems.Coordinates.GaussianGrid.ShiftLemmas

end RationalAbcReading.LocalGeometry
