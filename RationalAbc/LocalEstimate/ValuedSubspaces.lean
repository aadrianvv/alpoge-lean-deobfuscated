import RationalAbc.LocalEstimate.GeometryModel
import RationalAbc.LocalEstimate.FiltrationCone

/-!
# Subspace length and filtrations on a valued space

This completes project 11, P.M96269. GeometryModel already defines
`ValuedSpace.Sub`, the real length relative to zero, the complete valued
lattice on subspaces and the endomorphism version of rank-nullity.

The matrix version says that length splits into the length of an image
and the length of the intersection with the kernel. Relative lengths
are finite. Passing to real values gives the lattice distance as a sum
of the two directed relative lengths. Matrix images and inverse images
contract this distance.

Taking one copy per element of a finite index set multiplies subspace
length by the cardinality of the set. This bound permits lifting each
step of a filtration on the unit coordinate to the power filtration.

A morphism preserving lengths on all finite coordinate spaces reflects
order and preserves arbitrary joins and meets. The final filtration map
needs length preservation only on the unit coordinate.
-/

noncomputable section
namespace RationalAbcReading.LocalGeometry

-- Project 11 · P.M96269 · lines 43–50, 52–65, 69–124
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
namespace LinearSystems
universe u

namespace ValuedSpace
variable {R : Type} [CommRing R] (M : ValuedSpace.{u} R)
variable {M} {ι κ : Type} [Fintype ι] [Fintype κ]

def totalValue (M : ValuedSpace.{u} R) : ℝ := subspaceLength (⊤ : M.Sub Unit)

theorem length_top : subspaceLength (⊤ : M.Sub ι) = Fintype.card ι * M.totalValue := by
  rw [subspaceLength, MeasuredSystem2.rel_top_bot_eq_card_mul, ENNReal.toReal_mul, ENNReal.toReal_natCast, totalValue, subspaceLength]

theorem length_eq_map_add_kernel (t : Matrix κ ι R) (A : M.Sub ι) : subspaceLength A = subspaceLength (A.map t) + subspaceLength (A ⊓ SubmoduleModel.Sub.comap2 t ⊥) :=
  MeasuredSystem2.val_eq_add_val_inf_of_rel_eq (MeasuredSystem2.rel_map_eq_rel_comap _ t A ⊥)

theorem length_blockSum (A : M.Sub ι) (B : M.Sub κ) : subspaceLength (A.blockSum B : M.Sub (ι ⊕ κ)) = subspaceLength A + subspaceLength B := by
  rw [subspaceLength, MeasuredSystem2.rel_blockSum_bot, ENNReal.toReal_add (MeasuredSystem2.rel_ne_top _ _) (MeasuredSystem2.rel_ne_top _ _), subspaceLength, subspaceLength]

abbrev UnitFiltration (M : ValuedSpace.{u} R) := LatticeFiltration (M.Sub Unit)

theorem rel_eq_ofReal (A B : M.Sub ι) : M.rel A B = ENNReal.ofReal (ValuedLattice.rel A B) := by
  have h : ValuedLattice.rel A B = (M.rel A B).toReal := sub_eq_of_eq_add (MeasuredSystem2.val_eq_rel_add_val_inf A B)
  rw [h, ENNReal.ofReal_toReal (rel_ne_top A B)]

theorem rel_toReal (A B : M.Sub ι) : (M.rel A B).toReal = ValuedLattice.rel A B := by
  rw [rel_eq_ofReal, ENNReal.toReal_ofReal (ValuedLattice.rel_nonneg A B)]

theorem totalValue_unit : LinearSystems.totalValue (M.Sub Unit) = M.totalValue := rfl

theorem totalValue_subspaces : LinearSystems.totalValue (M.Sub ι) = Fintype.card ι * M.totalValue := length_top

-- Each subspace occupies its own coordinate block, so the lengths add.
theorem length_stack {J : Type} [Fintype J] (A : J → M.Sub ι) : subspaceLength (SubmoduleModel.Sub.stack A : M.Sub (ι × J)) = ∑ j, subspaceLength (A j) := by
  rw [subspaceLength, ← SubmoduleModel.Sub.pi_bot, MeasuredSystem2.rel_stack M.toMeasuredSystem, ENNReal.toReal_sum fun _ _ => rel_ne_top _ _]
  rfl

theorem length_pow (U : M.Sub Unit) : subspaceLength (U.pow ι : M.Sub ι) = Fintype.card ι * subspaceLength U := by
  rw [subspaceLength, ← SubmoduleModel.Sub.pow_bot, MeasuredSystem2.rel_pow, ENNReal.toReal_mul, ENNReal.toReal_natCast, subspaceLength]

theorem length_map_le (t : Matrix κ ι R) (A : M.Sub ι) : subspaceLength (A.map t : M.Sub κ) ≤ subspaceLength A :=
  (le_add_of_nonneg_right ENNReal.toReal_nonneg).trans (length_eq_map_add_kernel t A).ge

-- Control both directed relative lengths under the matrix map.
theorem latticeDistance_map_le (t : Matrix κ ι R) (A B : M.Sub ι) : ValuedLattice.latticeDistance (A.map t : M.Sub κ) (B.map t) ≤ ValuedLattice.latticeDistance A B := by
  simp only [ValuedLattice.distance_eq_sum, ← rel_toReal]
  gcongr
  exacts [rel_ne_top _ _, MeasuredSystem2.rel_map_le M.toMeasuredSystem t A B, rel_ne_top _ _, MeasuredSystem2.rel_map_le M.toMeasuredSystem t B A]

theorem latticeDistance_comap_le (t : Matrix κ ι R) (A B : M.Sub κ) :
    ValuedLattice.latticeDistance (A.comap2 t : M.Sub ι) (B.comap2 t) ≤ ValuedLattice.latticeDistance A B := by
  simp only [ValuedLattice.distance_eq_sum, ← rel_toReal]
  gcongr
  exacts [rel_ne_top _ _, MeasuredSystem2.rel_comap_le M.toMeasuredSystem t A B, rel_ne_top _ _, MeasuredSystem2.rel_comap_le M.toMeasuredSystem t B A]

theorem map_iSup {J : Sort*} (t : Matrix κ ι R) (A : J → M.Sub ι) :
    ((⨆ j, A j).map t : M.Sub κ) = ⨆ j, ((A j).map t : M.Sub κ) := (SubmoduleModel.Sub.gc_map_comap t).l_iSup

theorem comap_iInf {J : Sort*} (t : Matrix κ ι R) (A : J → M.Sub κ) :
    ((⨅ j, A j).comap2 t : M.Sub ι) = ⨅ j, ((A j).comap2 t : M.Sub ι) := (SubmoduleModel.Sub.gc_map_comap t).u_iInf

theorem coe_iSup_finite {J : Type} [Finite J] (A : J → M.Sub ι) : (⨆ j, A j).1 = ⨆ j, (A j).1 := by
  have := Fintype.ofFinite J
  rw [← Finset.sup_univ_eq_iSup, ← Finset.sup_univ_eq_iSup, SubmoduleModel.Sub.val_finset_sup]

theorem iSup_scaled_eq_map (t : Matrix κ ι R) (U : ι → M.Sub Unit) : (⨆ i, SubmoduleModel.Sub.mapVector (fun k => t k i) (U i) : M.Sub κ) =
    (SubmoduleModel.Sub.stack U).map (Matrix.of fun k (p : Unit × ι) => t k p.2) :=
  Subtype.ext ((coe_iSup_finite _).trans (MeasuredSystem2.iSup_scaled_eq_map t U))

theorem val_pow_sub_le (S T : M.Sub Unit) (_ : T ≤ S) :
    val (S.pow ι : M.Sub ι) - val (T.pow ι : M.Sub ι) ≤ Fintype.card ι * (val S - val T) := by
  simp only [val_eq_dim, length_pow, mul_sub, le_refl]

def powerFiltration (ι : Type) [Fintype ι] (x : M.UnitFiltration) : LatticeFiltration (M.Sub ι) :=
  LatticeFiltration.mapBounded ⟨SubmoduleModel.Sub.pow ι, fun _ _ => SubmoduleModel.Sub.pow_mono⟩ (Fintype.card ι) val_pow_sub_le SubmoduleModel.Sub.pow_top SubmoduleModel.Sub.pow_bot x

@[simp] theorem step_powerFiltration (x : M.UnitFiltration) (a : ℝ) : (powerFiltration ι x).step a = (x.step a).pow ι := rfl

/-- Require preservation of subspace lengths in every finite coordinate space. -/
def PreservesLength {M N : ValuedSpace.{u} R} (φ : M.toSubmoduleModel.Hom N.toSubmoduleModel) : Prop :=
  ∀ ι [Fintype ι] (A : M.Sub ι), subspaceLength (M := N) (φ.app ι A) = subspaceLength A

namespace PreservesLength
variable {M N P : ValuedSpace.{u} R} {φ : M.toSubmoduleModel.Hom N.toSubmoduleModel} (h : PreservesLength φ)

theorem identity (M : ValuedSpace.{u} R) : PreservesLength (SubmoduleModel.Hom.id2 M.toSubmoduleModel) := fun _ _ _ => rfl
include h

theorem comp {ψ : N.toSubmoduleModel.Hom P.toSubmoduleModel} (h' : PreservesLength ψ) : PreservesLength (ψ.comp φ) := fun ι _ A => (h' ι _).trans (h ι A)

theorem preserves_real_rel (A B : M.Sub ι) : ValuedLattice.rel (L := N.Sub ι) (φ.app ι A) (φ.app ι B) = ValuedLattice.rel A B := by
  simp only [ValuedLattice.rel, val_eq_dim, ← φ.app_inf, h ι]

theorem rel (A B : M.Sub ι) : N.rel (φ.app ι A) (φ.app ι B) = M.rel A B := by
  rw [rel_eq_ofReal, rel_eq_ofReal, h.preserves_real_rel]

theorem latticeDistance (A B : M.Sub ι) : ValuedLattice.latticeDistance (L := N.Sub ι) (φ.app ι A) (φ.app ι B) = ValuedLattice.latticeDistance A B := by
  rw [ValuedLattice.distance_eq_sum, ValuedLattice.distance_eq_sum, h.preserves_real_rel, h.preserves_real_rel]

theorem app_le_iff {A B : M.Sub ι} : φ.app ι A ≤ φ.app ι B ↔ A ≤ B :=
  ⟨fun l => ValuedLattice.le_of_rel_nonpos ((h.preserves_real_rel A B).symm.trans (ValuedLattice.relative_zero l)).le, φ.mono⟩

theorem app_injective : Function.Injective (φ.app ι) := fun _ _ e => le_antisymm (h.app_le_iff.1 e.le) (h.app_le_iff.1 e.ge)

theorem totalValue : N.totalValue = M.totalValue := by rw [ValuedSpace.totalValue, ← φ.app_top, h, ValuedSpace.totalValue]

theorem app_iSup {J : Sort*} (A : J → M.Sub ι) :
    φ.app ι (⨆ j, A j) = (⨆ j, φ.app ι (A j) : N.Sub ι) :=
  MeasuredSystem2.map_iSup (L := M.Sub ι) (L' := N.Sub ι) (φ.app ι) (h ι) A

theorem app_iInf {J : Sort*} (A : J → M.Sub ι) :
    φ.app ι (⨅ j, A j) = (⨅ j, φ.app ι (A j) : N.Sub ι) :=
  MeasuredSystem2.map_iInf (L := M.Sub ι) (L' := N.Sub ι) (φ.app ι) (h ι) A
end PreservesLength

theorem preservesLength_of_preserves_rel {M N : ValuedSpace.{u} R} {φ : M.toSubmoduleModel.Hom N.toSubmoduleModel}
    (h : ∀ ι [Fintype ι] A B, N.rel (φ.app ι A) (φ.app ι B) = M.rel A B) : PreservesLength φ := fun ι _ A => by
  rw [subspaceLength, ← φ.app_bot, h, subspaceLength]

def mapUnitFiltration {M N : ValuedSpace.{u} R} (φ : M.toSubmoduleModel.Hom N.toSubmoduleModel) (h : ∀ A : M.Sub Unit, subspaceLength (M := N) (φ.app Unit A) = subspaceLength A)
    (x : M.UnitFiltration) : N.UnitFiltration :=
  LatticeFiltration.mapPreserving (⟨φ.app Unit, OrderHomClass.mono (φ.app Unit)⟩ : M.Sub Unit →o N.Sub Unit) h (φ.app Unit).map_top' x

end ValuedSpace

end LinearSystems

end RationalAbcReading.LocalGeometry
end
