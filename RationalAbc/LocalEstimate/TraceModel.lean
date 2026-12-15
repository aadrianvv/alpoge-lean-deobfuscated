import RationalAbc.LocalEstimate.TraceOperators
import RationalAbc.LocalEstimate.CellProjectors

/-!
# Take cell projections through the quotient

Reading of Alpöge–Anonymous–Claude, project 11.
The subalgebra stabilizing the two endpoints acts on the quotient.
The total function inducedOperator is zero outside this subalgebra,
so its additive and multiplicative laws explicitly require membership.
A grid index subtracts two integer floors and can be negative away
from the truncated strip. TraceInput asks for preservation of grid
stability under the specified identification of grid spaces with traces.
-/

noncomputable section

namespace RationalAbcReading.LocalGeometry

open LinearSystems.Coordinates.GaussianGrid LinearSystems.Coordinates.WittCoordinates

open LinearSystems.Coordinates (LatticeExpression)

-- Project 11 · P.M32817 · lines 9–15, 157–158, 163–186
section
open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
namespace LinearSystems.Coordinates.GaussianGrid
open ValuedSpace SubmoduleModel

variable {K : Type} [Field K] {M : ValuedSpace.{0} K}
section SubmoduleSequence
variable {κ : Type} [Fintype κ] {A B : M.Sub κ}
def stabilizerPair (b a : M.Sub Unit) : Subalgebra K M.toSubmoduleModel.endomorphismAlgebra where
  carrier := {f | a.mapEnd f ≤ a ∧ b.mapEnd f ≤ b}
  mul_mem' {f g} hf hg := ⟨(Sub.mapEnd_mul f g a).trans_le (((Sub.gc_mapEnd_comapEnd f).monotone_l hg.1).trans hf.1),
    (Sub.mapEnd_mul f g b).trans_le (((Sub.gc_mapEnd_comapEnd f).monotone_l hg.2).trans hf.2)⟩
  add_mem' {f g} hf hg := ⟨(Sub.mapEnd_add_le f g a).trans (sup_le hf.1 hg.1),
    (Sub.mapEnd_add_le f g b).trans (sup_le hf.2 hg.2)⟩
  algebraMap_mem' r := by
    constructor <;> rintro _ ⟨x, hx, rfl⟩ <;> exact Submodule.smul_mem _ r hx
theorem exists_action_on_quotient {b a : M.Sub Unit} (h : b ≤ a) : ∃ ψ : stabilizerPair b a →ₐ[K] (M.subquotient b a h).toSubmoduleModel.endomorphismAlgebra,
    (∀ f (S : M.Sub Unit), S ≤ a → (traceTo h Unit S).mapEnd (ψ f) = traceTo h Unit (S.mapEnd f.1)) ∧
    ∀ f, ψ f = 0 ↔ a.mapEnd f.1 ≤ b := by
  choose g hg using fun f : stabilizerPair b a => SubquotientAction.exists_induced h f.1 f.2.1 f.2.2
  have scalar : ∀ r, g (algebraMap K _ r) = algebraMap K _ r := fun r =>
    (hg _).unique (SubquotientAction.induces_scalar h r) (algebraMap K (stabilizerPair b a) r).2.1
  exact ⟨{ toFun := g
           map_one' := by simpa using scalar 1
           map_zero' := by simpa using scalar 0
           map_mul' f f' := (hg _).unique ((hg f).mul (hg f') f'.2.1) (f * f').2.1
           map_add' f f' := (hg _).unique ((hg f).add (hg f') f.2.1 f'.2.1) (f + f').2.1
           commutes' := scalar },
    fun f _ hS => (hg f).mapEnd_traceTo f.2.1 hS, fun f => (hg f).eq_zero_iff f.2.1⟩
end SubmoduleSequence

end LinearSystems.Coordinates.GaussianGrid
end

-- Project 11 · P.M79861 · lines 8–35, 50–53, 60–71, 74
section
open scoped BigOperators
namespace LinearSystems.Coordinates.GaussianGrid.InducedOperators
open ValuedSpace SubmoduleModel

section Descent
variable {K : Type} [Field K] {M : ValuedSpace.{0} K} {b a : M.Sub Unit} (h : b ≤ a)

def quotientAction : stabilizerPair b a →ₐ[K] (M.subquotient b a h).toSubmoduleModel.endomorphismAlgebra := (exists_action_on_quotient h).choose

open Classical in
def inducedOperator (f : M.toSubmoduleModel.endomorphismAlgebra) : (M.subquotient b a h).toSubmoduleModel.endomorphismAlgebra := if hf : f ∈ stabilizerPair b a then quotientAction h ⟨f, hf⟩ else 0

variable {h} {f g : M.toSubmoduleModel.endomorphismAlgebra}

theorem inducedOperator_eq (hf : f ∈ stabilizerPair b a) : inducedOperator h f = quotientAction h ⟨f, hf⟩ := dite_eq_left hf

theorem inducedOperator_one : inducedOperator h 1 = 1 := (inducedOperator_eq (one_mem _)).trans (map_one (quotientAction h))

theorem inducedOperator_zero : inducedOperator h 0 = 0 := (inducedOperator_eq (zero_mem _)).trans (map_zero (quotientAction h))

theorem inducedOperator_mul (hf : f ∈ stabilizerPair b a) (hg : g ∈ stabilizerPair b a) : inducedOperator h (f * g) = inducedOperator h f * inducedOperator h g := by
  rw [inducedOperator_eq hf, inducedOperator_eq hg, inducedOperator_eq (mul_mem hf hg), ← map_mul]
  rfl

theorem inducedOperator_add (hf : f ∈ stabilizerPair b a) (hg : g ∈ stabilizerPair b a) : inducedOperator h (f + g) = inducedOperator h f + inducedOperator h g := by
  rw [inducedOperator_eq hf, inducedOperator_eq hg, inducedOperator_eq (add_mem hf hg), ← map_add]
  rfl
theorem image_traceTo (hf : f ∈ stabilizerPair b a) {S : M.Sub Unit} (hS : S ≤ a) :
    (traceTo h Unit S).mapEnd (inducedOperator h f) = traceTo h Unit (S.mapEnd f) := by
  rw [inducedOperator_eq hf]
  exact (exists_action_on_quotient h).choose_spec.1 ⟨f, hf⟩ S hS
variable (h)
theorem trace_le_iff {S T : M.Sub Unit} : traceTo h Unit S ≤ traceTo h Unit T ↔ S ⊓ a ≤ T ⊓ a ⊔ b := by
  rw [traceTo_le_iff, Sub.pow_unit, Sub.pow_unit]

theorem trace_ceiling : traceTo h Unit a = ⊤ := by
  rw [← traceTo_top h Unit]
  exact le_antisymm ((traceTo h Unit).mono le_top) ((trace_le_iff h).2 (by simp))

theorem trace_clip (S : M.Sub Unit) : traceTo h Unit (S ⊓ a ⊔ b) = traceTo h Unit S :=
  le_antisymm ((trace_le_iff h).2 inf_le_left)
    ((trace_le_iff h).2 (le_sup_of_le_left (le_inf le_sup_left inf_le_right)))

end Descent
end LinearSystems.Coordinates.GaussianGrid.InducedOperators
end

-- Project 11 · P.M09775 · lines 10–17, 68–76, 80–82
section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
namespace LinearSystems
universe u

namespace ValuedSpace
variable {R : Type} [CommRing R] {M : ValuedSpace.{u} R} {ι : Type} [Fintype ι]
theorem exists_cell_action {Ω : Type*} [MeasurableSpace Ω] (C : MeasureLattice Ω (M.Sub Unit)) :
    ∃ e : Set Ω → M.toSubmoduleModel.endomorphismAlgebra, e Set.univ = 1 ∧
      (∀ E F, MeasurableSet E → MeasurableSet F → e (E ∩ F) = e E * e F) ∧
      (∀ E F, MeasurableSet E → MeasurableSet F → Disjoint E F → e (E ∪ F) = e E + e F) ∧
      (∀ E, MeasurableSet E → SubmoduleModel.Sub.mapEnd (e E) ⊤ = C.cell E) ∧
      ∀ S, C.RespectsCells S ↔ ∀ E, MeasurableSet E → SubmoduleModel.Sub.mapEnd (e E) S ≤ S := by
  obtain ⟨e, he⟩ := Endomorphisms.exists_cell_projectors C
  exact ⟨e, Endomorphisms.projector_univ he, fun _ _ => Endomorphisms.projector_inter he, fun _ _ => Endomorphisms.projector_union he, fun E hE => (he E hE).2.1,
    Endomorphisms.respectsCells_iff_stable he⟩
end ValuedSpace

end LinearSystems
end

-- Project 11 · P.M31764 · lines 8–12, 65–66, 85, 89–91, 101, 165–167
section
open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
namespace LinearSystems.Coordinates.GaussianGrid
open ValuedSpace SubmoduleModel
section Geometry
variable {B : Type} [Fintype B] [DecidableEq B] (p : ℕ) [Fact p.Prime]
variable {p} {j : B → ℕ}
namespace GaussianModel
variable {Ω : ValuedSpace.{0} (PrimeFieldClosure p)} {κ : ℝ} (X : GaussianModel p Ω j κ)
def e : Set (PairSample B) → Ω.toSubmoduleModel.endomorphismAlgebra := (exists_cell_action X.C).choose
end GaussianModel
end Geometry

end LinearSystems.Coordinates.GaussianGrid
end

-- Project 11 · P.M17319 · lines 11–30
section
open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
namespace LinearSystems.Coordinates.GaussianGrid
open ValuedSpace SubmoduleModel

variable {B : Type} [Fintype B] [DecidableEq B] {p : ℕ} [Fact p.Prime] {j : B → ℕ} {Ω : ValuedSpace.{0} (PrimeFieldClosure p)} {κ : ℝ}

namespace GaussianModel
variable (X : GaussianModel p Ω j κ)
theorem cell_action : X.e Set.univ = 1 ∧
    (∀ E F, MeasurableSet E → MeasurableSet F → X.e (E ∩ F) = X.e E * X.e F) ∧
    (∀ E F, MeasurableSet E → MeasurableSet F → Disjoint E F → X.e (E ∪ F) = X.e E + X.e F) ∧
    (∀ E, MeasurableSet E → Sub.mapEnd (X.e E) ⊤ = X.C.cell E) ∧
    ∀ S, X.C.RespectsCells S ↔ ∀ E, MeasurableSet E → Sub.mapEnd (X.e E) S ≤ S := (exists_cell_action X.C).choose_spec
theorem liftBase_le_ceiling (P : BoxParameters) : X.liftBase P ≤ X.M P :=
  X.C.cell_mono_ae (P.measurable_outerRegion.diff P.measurable_truncatedStrip) P.measurable_outerRegion Set.sdiff_subset.eventuallyLE
abbrev traceSpace (P : BoxParameters) : ValuedSpace.{0} (PrimeFieldClosure p) := Ω.subquotient (X.liftBase P) (X.M P) (X.liftBase_le_ceiling P)
abbrev traceCell (P : BoxParameters) (S : Ω.Sub Unit) : (X.traceSpace P).Sub Unit := traceTo (X.liftBase_le_ceiling P) Unit S
def gridIndex (P : BoxParameters) (D : ℕ) (ω : PairSample B) (β : B) : ℤ := ⌊(P.A + P.Δ) * (p : ℝ) ^ D⌋ - ⌊(ω β).1 * (p : ℝ) ^ D⌋
end GaussianModel
end LinearSystems.Coordinates.GaussianGrid
end

-- Project 11 · P.M57609 · lines 3–8, 17–20, 130
section
open Filter MeasureTheory
open scoped NNReal BigOperators
namespace PrimeGeometry.Estimates
open LinearSystems LinearSystems.ValuedSpace LinearSystems.SubmoduleModel
open LinearSystems.Coordinates (LatticeExpression)
def TraceInput : Prop := ∀ (p : ℕ) [Fact p.Prime] (B : Type) [Fintype B] [DecidableEq B] (j : B → ℕ)
  (Ω : ValuedSpace.{0} (PrimeFieldClosure p)) (κ : ℝ) (X : GaussianModel p Ω j κ) (P : BoxParameters) (D : ℕ) (G : GridProjections (X.traceSpace P) (B → ℕ)),
  (∀ H : Set (B → ℕ), G.gridSpace H = X.traceCell P (X.C.cell {ω | ∃ h ∈ H, ∀ β, GaussianModel.gridIndex (p := p) P D ω β = h β})) →
  ∀ S, X.C.RespectsCells S → G.IsGridStable (X.traceCell P S)
end PrimeGeometry.Estimates
end

end RationalAbcReading.LocalGeometry
