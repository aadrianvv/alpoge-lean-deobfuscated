import RationalAbc.LocalEstimate.RelativeCells

/-!
# Testing operators on an image

Reading of Alpöge–Anonymous–Claude, project 11, P.M07586.
An idempotent fixes its image. If two operators multiply to zero,
the first kills the image of the second. These two tests determine
the action of a cell projection on each side of the cell.
-/

noncomputable section

namespace RationalAbcReading.LocalGeometry

open LinearSystems.Coordinates.GaussianGrid LinearSystems.Coordinates.WittCoordinates

open LinearSystems.Coordinates (LatticeExpression)

-- Project 11 · P.M07586 · lines 7–14, 29–31, 36–44, 92, 170
section
open Filter Topology
namespace LinearSystems.Endomorphisms
universe u
open SubmoduleModel SubmoduleModel.Sub ValuedSpace

section Elements
variable {R : Type} [CommRing R] {M : SubmoduleModel.{u} R} {ι : Type} [Fintype ι]
theorem image_top_eq_bot_iff {f : M.endomorphismAlgebra} : (⊤ : M.Sub Unit).mapEnd f = ⊥ ↔ f = 0 := by
  refine ⟨fun h => Subtype.ext (LinearMap.ext fun w => ?_), fun h => h ▸ mapEnd_zero ⊤⟩
  exact congrFun (mem_bot2.1 (h.le ⟨fun _ => w, trivial, rfl⟩)) ()
theorem idempotent_fixes_image {e : M.endomorphismAlgebra} (he : e * e = e) {x : ι → M.W} (hx : x ∈ ((⊤ : M.Sub ι).mapEnd e).1)
    (i : ι) : e.1 (x i) = x i := by
  obtain ⟨y, -, rfl⟩ := hx
  exact LinearMap.congr_fun (congrArg Subtype.val he) (y i)

theorem zero_on_image_of_mul_eq_zero {e e' : M.endomorphismAlgebra} (h : e * e' = 0) {x : ι → M.W}
    (hx : x ∈ ((⊤ : M.Sub ι).mapEnd e').1) (i : ι) : e.1 (x i) = 0 := by
  obtain ⟨y, -, rfl⟩ := hx
  exact LinearMap.congr_fun (congrArg Subtype.val h) (y i)
end Elements
end LinearSystems.Endomorphisms
end

end RationalAbcReading.LocalGeometry
