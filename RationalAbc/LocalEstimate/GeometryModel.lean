import RationalAbc.LocalEstimate.GeometryLattices
import RationalAbc.Elimination.GridSubstitution

/-!
# The concrete spaces in the two lift estimates

The Gaussian model supplies measurable cells. In the operator model a
family of orthogonal idempotents splits the ambient space into grid
pieces. The lift sends subspaces of the former to subspaces of the
latter. Its length estimate has a one-sided error on each subspace.

Each atom of a lattice expression has an interpretation in each space.
The two interpretations of a weight constraint agree under the lift.
For a point constraint one must pay the threshold estimate. The final
five predicates specify the inputs and the required bound on all words.

The declarations retain the nominal types of the project 11 setup,
including the duality, depth, shift and scale conditions.
-/

noncomputable section
namespace RationalAbcReading.LocalGeometry

-- Project 11 · P.M96269 · lines 9–42, 51, 66–68
section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
namespace LinearSystems
universe u

namespace ValuedSpace
variable {R : Type} [CommRing R] (M : ValuedSpace.{u} R)
abbrev Sub (ι : Type) := M.toSubmoduleModel.Sub ι
variable {M} {ι κ : Type} [Fintype ι] [Fintype κ]
def subspaceLength (A : M.Sub ι) : ℝ := (M.rel A ⊥).toReal
theorem exists_isLUB (s : Set (M.Sub ι)) : ∃ b, IsLUB s b := MeasuredSystem2.subspaces_have_lub s
theorem exists_isGLB2 (s : Set (M.Sub ι)) : ∃ b, IsGLB s b := MeasuredSystem2.subspaces_have_glb s
theorem length_modular (A B : M.Sub ι) : subspaceLength (A ⊔ B) + subspaceLength (A ⊓ B) = subspaceLength A + subspaceLength B := MeasuredSystem2.val_sup_add_val_inf A B
theorem length_strictMono : StrictMono (subspaceLength : M.Sub ι → ℝ) := MeasuredSystem2.strictMono_val
theorem exists_limit_of_monotone (a : ℕ → M.Sub ι) (h : Monotone a) (_ : BddAbove (Set.range fun n => subspaceLength (a n))) :
    ∃ b, (∀ n, a n ≤ b) ∧ Tendsto (fun n => subspaceLength (a n)) atTop (𝓝 (subspaceLength b)) := MeasuredSystem2.exists_upper_bound_tendsto_val a h
theorem exists_limit_of_antitone (a : ℕ → M.Sub ι) (h : Antitone a) (_ : BddBelow (Set.range fun n => subspaceLength (a n))) :
    ∃ b, (∀ n, b ≤ a n) ∧ Tendsto (fun n => subspaceLength (a n)) atTop (𝓝 (subspaceLength b)) := MeasuredSystem2.exists_lower_bound_tendsto_val a h
theorem dim_bot : subspaceLength (⊥ : M.Sub ι) = 0 := by rw [subspaceLength, M.relative_zero le_rfl]; rfl
instance : CompleteValuedLattice (M.Sub ι) where
  __ := (inferInstance : Lattice (M.toSubmoduleModel.Sub ι))
  __ := (inferInstance : BoundedOrder (M.toSubmoduleModel.Sub ι))
  sSup s := (exists_isLUB s).choose
  sInf s := (exists_isGLB2 s).choose
  isLUB_sSup s := (exists_isLUB s).choose_spec
  isGLB_sInf s := (exists_isGLB2 s).choose_spec
  val := subspaceLength
  valuation_sup_add_inf := length_modular
  strict := length_strictMono
  up := exists_limit_of_monotone
  down := exists_limit_of_antitone
  val_bot := dim_bot
theorem val_eq_dim (A : M.Sub ι) : val A = subspaceLength A := rfl
theorem rel_ne_top (A B : M.Sub ι) : M.rel A B ≠ ∞ := MeasuredSystem2.rel_ne_top A B
theorem dim_eq_endo_add_ker (f : M.toSubmoduleModel.endomorphismAlgebra) (A : M.Sub ι) :
    subspaceLength A = subspaceLength (A.mapEnd f : M.Sub ι) + subspaceLength (A ⊓ SubmoduleModel.Sub.comapEnd f ⊥) :=
  MeasuredSystem2.val_eq_add_val_inf_of_rel_eq (MeasuredSystem2.rel_endMap_eq_rel_endComap _ f A ⊥)
end ValuedSpace
end LinearSystems
end

-- Project 11 · P.M25147 · lines 11–27, 29–35, 41–46, 131–134
section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
namespace LinearSystems
universe u

structure MeasureLattice (Ω : Type*) [MeasurableSpace Ω] (L : Type*) [CompleteValuedLattice L] where
  ν : Measure Ω
  fin : IsFiniteMeasure ν
  cell : Set Ω → L
  cellUniv : cell Set.univ = ⊤
  cellInter : ∀ E F, MeasurableSet E → MeasurableSet F → cell (E ∩ F) = cell E ⊓ cell F
  cellUnion : ∀ E F, MeasurableSet E → MeasurableSet F → cell (E ∪ F) = cell E ⊔ cell F
  valCell : ∀ E, MeasurableSet E → val (cell E) = ν.real E
attribute [instance] MeasureLattice.fin
namespace MeasureLattice
variable {Ω : Type*} [MeasurableSpace Ω] {L : Type*} [CompleteValuedLattice L] (C : MeasureLattice Ω L)
theorem cell_empty : C.cell ∅ = ⊥ := CompleteValuedLattice.eq_bot_of_val_nonpos (by rw [C.valCell _ .empty]; simp)
theorem cell_mono_ae {E F : Set Ω} (hE : MeasurableSet E) (hF : MeasurableSet F) (h : E ≤ᵐ[C.ν] F) :
    C.cell E ≤ C.cell F := by
  refine ValuedLattice.le_of_rel_nonpos (sub_nonpos.2 ?_)
  rw [← C.cellInter E F hE hF, C.valCell E hE, C.valCell _ (hE.inter hF)]
  refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
  filter_upwards [h] with ω hω hE using ⟨hE, hω hE⟩
private theorem cell_disjoint {E F : Set Ω} (hE : MeasurableSet E) (hF : MeasurableSet F) (h : Disjoint E F) :
    Disjoint (C.cell E) (C.cell F) := by
  rw [disjoint_iff, ← C.cellInter E F hE hF, h.inter_eq, C.cell_empty]
theorem cell_isCompl {E : Set Ω} (hE : MeasurableSet E) : IsCompl (C.cell E) (C.cell Eᶜ) :=
  ⟨C.cell_disjoint hE hE.compl disjoint_compl_right,
    by rw [codisjoint_iff, ← C.cellUnion _ _ hE hE.compl, Set.union_compl_self, C.cellUniv]⟩
def RespectsCells (S : L) : Prop := ∀ E, MeasurableSet E → S = S ⊓ C.cell E ⊔ S ⊓ C.cell Eᶜ
theorem cell_isCellSplit {E : Set Ω} (hE : MeasurableSet E) : C.RespectsCells (C.cell E) := fun F hF => by
  rw [← C.cellInter E F hE hF, ← C.cellInter E _ hE hF.compl, ← C.cellUnion _ _ (hE.inter hF) (hE.inter hF.compl),
    Set.inter_union_compl]
end MeasureLattice
end LinearSystems
end

-- Project 11 · P.M32817 · lines 9–28
section
open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
namespace LinearSystems.Coordinates.GaussianGrid
open ValuedSpace SubmoduleModel

variable {K : Type} [Field K] {M : ValuedSpace.{0} K}

structure GridProjections (M : ValuedSpace.{0} K) (ι : Type) where
  π : ι →₀ M.toSubmoduleModel.endomorphismAlgebra
  idem : ∀ i, π i * π i = π i
  orthogonal : ∀ i i', i ≠ i' → π i * π i' = 0
  total : π.sum (fun _ f => f) = 1

namespace GridProjections
variable {ι : Type} (G : GridProjections M ι)
open Classical in
def projectGrid (s : Set ι) : M.toSubmoduleModel.endomorphismAlgebra := G.π.sum fun i f => if i ∈ s then f else 0
def gridSpace (s : Set ι) : M.Sub Unit := Sub.mapEnd (G.projectGrid s) ⊤
def IsGridStable (S : M.Sub Unit) : Prop := ∀ i, S.mapEnd (G.π i) ≤ S
end GridProjections
end LinearSystems.Coordinates.GaussianGrid
end

open LinearSystems

-- Project 11 · P.M31764 · lines 8–40, 59, 63–82, 85, 89–90, 93–95, 101, 165–167
section
open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
namespace LinearSystems.Coordinates.GaussianGrid
open ValuedSpace SubmoduleModel

abbrev PrimeFieldClosure (p : ℕ) [Fact p.Prime] : Type := AlgebraicClosure (ZMod p)

section OrderedLevels
variable {B : Type} [Fintype B]
abbrev PairSample (B : Type) : Type := B → ℝ × ℝ
def gaussianPairs (j : B → ℕ) (κ : ℝ) : Measure (PairSample B) := Measure.pi fun β =>
  (gaussianReal 0 ((j β + 1) * κ).toNNReal).prod (gaussianReal 0 ((j β + 1) * κ).toNNReal)
def weightedSum (s t : B → ℝ≥0) (ω : PairSample B) : ℝ := ∑ β, (s β * (ω β).1 + t β * (ω β).2)
def pairSum (ω : PairSample B) (β : B) : ℝ := (ω β).1 + (ω β).2
def nonnegativeIndicator [DecidableEq B] (T : Finset B) : B → ℝ≥0 := fun β => if β ∈ T then 1 else 0

structure BoxParameters where
  A : ℝ
  N : ℝ
  Δ : ℝ
  R : ℝ
  ε : ℝ
  r : ℝ
  s : ℝ

namespace BoxParameters
variable (P : BoxParameters)
def outerRegion : Set (PairSample B) := {ω | ∀ β, P.A ≤ pairSum ω β ∧ 0 ≤ (ω β).2}
def outerTail : Set (PairSample B) := P.outerRegion ∩ ({ω | ∃ β, P.A + P.Δ ≤ pairSum ω β} ∪ {ω | P.N ≤ ∑ β, (ω β).2})
def uncutStrip : Set (PairSample B) := {ω | ∀ β, P.A ≤ pairSum ω β ∧ pairSum ω β < P.A + P.Δ}
def truncatedStrip : Set (PairSample B) := P.uncutStrip ∩ {ω | ∀ β, 0 ≤ (ω β).2 ∧ (ω β).2 < P.R}
def y (ω : PairSample B) (β : B) : ℝ := P.A + P.Δ - (ω β).1
end BoxParameters
end OrderedLevels

section Geometry
variable {B : Type} [Fintype B] [DecidableEq B] (p : ℕ) [Fact p.Prime]

structure GaussianModel (Ω : ValuedSpace.{0} (PrimeFieldClosure p)) (j : B → ℕ) (κ : ℝ) where
  C : MeasureLattice (PairSample B) (Ω.Sub Unit)
  law : C.ν = gaussianPairs j κ
  Y : (B → ℤ) → (B → ℝ≥0) → (B → ℝ≥0) → ℝ → Ω.Sub Unit
  zero_eq_cell : ∀ s t c, Y 0 s t c = C.cell {ω | c ≤ weightedSum s t ω}
  fix : ∀ z s t c, s ≤ t → Y z s t c = Y 0 s t c
  move : ∀ z, ∃ g : Ω.Sub Unit ≃o Ω.Sub Unit, (∀ S, subspaceLength (g S) = subspaceLength S) ∧ ∀ s t c, g (Y 0 s t c) = Y z s t c
  shifted_step_split_sum_cell : ∀ β c (F : Set (B → ℝ)), MeasurableSet F →
    Y (Pi.single β (p ^ j β)) (Pi.single β 1) 0 c =
      Y (Pi.single β (p ^ j β)) (Pi.single β 1) 0 c ⊓ C.cell (pairSum ⁻¹' F) ⊔
        Y (Pi.single β (p ^ j β)) (Pi.single β 1) 0 c ⊓ C.cell (pairSum ⁻¹' F)ᶜ
  meet : ∀ β (E : Set (PairSample B)) (a a' s : ℝ), MeasurableSet E → 0 ≤ s →
    (∀ ω ∈ E, a ≤ (ω β).1 ∧ (ω β).1 + (j β * (ω β).1 + (ω β).2) / (j β + 1) + s ≤ a + a') →
    subspaceLength (C.cell E ⊓ Y (Pi.single β (p ^ j β)) (Pi.single β 1) 0 a') ≤ Real.exp (-s ^ 2 / (4 * κ)) * C.ν.real E

variable {p} {j : B → ℕ}
namespace GaussianModel
variable {Ω : ValuedSpace.{0} (PrimeFieldClosure p)} {κ : ℝ} (X : GaussianModel p Ω j κ)
def M (P : BoxParameters) : Ω.Sub Unit := X.C.cell P.outerRegion
def boundarySpace (P : BoxParameters) : Ω.Sub Unit := X.C.cell P.outerTail
def liftBase (P : BoxParameters) : Ω.Sub Unit := X.C.cell (P.outerRegion \ P.truncatedStrip)
end GaussianModel
end Geometry

end LinearSystems.Coordinates.GaussianGrid
end

-- Project 11 · P.M36453 · lines 7–95, 106
section
namespace LinearSystems.Coordinates.WittCoordinates
open MvPolynomial

def Coordinate {ι : Type} (dep : ι → ℕ) : Type := {v : ι × ℕ // v.2 < dep v.1}

instance {ι : Type} [DecidableEq ι] (dep : ι → ℕ) : DecidableEq (Coordinate dep) := Subtype.instDecidableEq

theorem finite_wittCoordIdx {ι : Type} [Finite ι] (dep : ι → ℕ) : Finite (Coordinate dep) :=
  Finite.of_injective (fun v : Coordinate dep => (⟨v.1.1, ⟨v.1.2, v.2⟩⟩ : Σ l, Fin (dep l))) fun v w h => by
    obtain ⟨⟨l, j⟩, hWitness⟩ := v
    obtain ⟨⟨l', j'⟩, hw⟩ := w
    simp only [Sigma.mk.injEq] at h
    obtain ⟨rfl, h⟩ := h
    have : j = j' := by simpa using h
    subst this; rfl

instance {ι : Type} [Finite ι] (dep : ι → ℕ) : Fintype (Coordinate dep) := @Fintype.ofFinite _ (finite_wittCoordIdx dep)

abbrev CoordPolynomial (K : Type) [CommRing K] {ι : Type} (dep : ι → ℕ) : Type := MvPolynomial (Coordinate dep) K

abbrev WittMultiIndex {ι : Type} (dep : ι → ℕ) : Type := Coordinate dep →₀ ℕ

abbrev CoordinateFamily (p : ℕ) (ι : Type) (S : Type) : Type := ι → WittVector p S

variable (p : ℕ) {ι : Type} {dep : ι → ℕ}

def coordWeight (v : Coordinate dep) : ℝ := (p : ℝ) ^ (v.1.2 + 1) / (p : ℝ) ^ dep v.1.1

def indexWeight (ω : ι → ℝ) (a : WittMultiIndex dep) : ℝ := Finsupp.weight (fun v => ω v.1.1 * coordWeight p v) a

def slotDegree [DecidableEq ι] (a : WittMultiIndex dep) (l : ι) : ℕ := Finsupp.weight (fun v : Coordinate dep => if v.1.1 = l then p ^ v.1.2 else 0) a

section Lifts
variable (K : Type) [CommRing K] (dep)

def weightAtMost (ω : ι → ℝ) (γ : ℝ) : Submodule K (CoordPolynomial K dep) := restrictSupport K {a | indexWeight p ω a ≤ γ}
def weightBelow (ω : ι → ℝ) (γ : ℝ) : Submodule K (CoordPolynomial K dep) := restrictSupport K {a | indexWeight p ω a < γ}
def weightAtLeast (ω : ι → ℝ) (γ : ℝ) : Submodule K (CoordPolynomial K dep) := restrictSupport K {a | γ ≤ indexWeight p ω a}
def weightAbove (ω : ι → ℝ) (γ : ℝ) : Submodule K (CoordPolynomial K dep) := restrictSupport K {a | γ < indexWeight p ω a}
def exactWeight (ω : ι → ℝ) (γ : ℝ) : Submodule K (CoordPolynomial K dep) := restrictSupport K {a | indexWeight p ω a = γ}

abbrev truncatedSpace (T : ℝ) : Submodule K (CoordPolynomial K dep) := weightBelow p dep K 1 T

abbrev TruncatedDual (T : ℝ) : Type := Module.Dual K (truncatedSpace p dep K T)

def truncatedAnnihilator (T : ℝ) (N : Submodule K (CoordPolynomial K dep)) : Submodule K (TruncatedDual p dep K T) :=
  (N.comap (truncatedSpace p dep K T).subtype).dualAnnihilator
end Lifts

variable [Fact p.Prime]

section maps
variable {p} (K : Type) [CommRing K]

def ev (dep : ι → ℕ) {S : Type} [CommRing S] [Algebra K S] (z : CoordinateFamily p ι S) : CoordPolynomial K dep →ₐ[K] S :=
  aeval fun v => (z v.1.1).coeff v.1.2

def CoordinateFamily.map {S S' : Type} [CommRing S] [CommRing S'] (f : S →+* S') (z : CoordinateFamily p ι S) : CoordinateFamily p ι S' :=
  fun l => WittVector.map f (z l)

variable (p dep) in
def wittVariables : CoordinateFamily p ι (CoordPolynomial K dep) := fun l =>
  WittVector.mk p fun j => if h : j < dep l then X (⟨(l, j), h⟩ : Coordinate dep) else 0

variable (p dep) in
def wittAdditionPullback : CoordPolynomial K dep →ₐ[K] CoordPolynomial (CoordPolynomial K dep) dep :=
  ev K dep (CoordinateFamily.map (C : CoordPolynomial K dep →+* CoordPolynomial (CoordPolynomial K dep) dep) (wittVariables p dep K) + wittVariables p dep (CoordPolynomial K dep))

variable (p) in
def D (I : WittMultiIndex dep) : Module.End K (CoordPolynomial K dep) :=
  ((lcoeff (CoordPolynomial K dep) I).restrictScalars K).comp (wittAdditionPullback p dep K).toLinearMap

variable (dep) in
def translateWitt (y : CoordinateFamily p ι K) : CoordPolynomial K dep →ₐ[K] CoordPolynomial K dep :=
  ev K dep (CoordinateFamily.map (C : K →+* CoordPolynomial K dep) y + wittVariables p dep K)

variable (dep) in
def translatedWeightAbove (y : CoordinateFamily p ι K) (ω : ι → ℝ) (θ : ℝ) : Submodule K (CoordPolynomial K dep) :=
  (weightAbove p dep K ω θ).comap (translateWitt dep K y).toLinearMap

variable (p) in
def integerWittPoint (y : ι → ℤ) : CoordinateFamily p ι K := fun l => (y l : WittVector p K)

def CoordinateFamily.iterateFrobenius {S : Type} [CommRing S] (i : ι → ℕ) (z : CoordinateFamily p ι S) : CoordinateFamily p ι S :=
  fun l => (⇑(WittVector.frobenius (p := p) (R := S)))^[i l] (z l)
end maps

def indicatorWeight [DecidableEq ι] (T : Finset ι) : ι → ℝ := fun l => if l ∈ T then 1 else 0
end LinearSystems.Coordinates.WittCoordinates
end

-- Project 11 · P.M29448 · lines 12–19, 84
section
namespace LinearSystems.Coordinates.GaussianGrid
open ValuedSpace SubmoduleModel

variable {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ)

abbrev slotLevel : WittCoordinates.Coordinate dep → ℕ := fun β => β.1.2
variable {dep}
def coordinatesOverSlots (dep : ι → ℕ) (T : Finset ι) : Finset (WittCoordinates.Coordinate dep) := Finset.univ.filter fun β => β.1.1 ∈ T
end LinearSystems.Coordinates.GaussianGrid
end

-- Project 11 · P.M41727 · lines 11–19, 22–25, 31–34, 104, 172
section
namespace LinearSystems.Coordinates

inductive LatticeExpression (α : Type)
  | atom (a : α)
  | sup (x y : LatticeExpression α)
  | inf (x y : LatticeExpression α)

namespace LatticeExpression
variable {α β γ : Type}
def eval {L : Type*} [Lattice L] (f : α → L) : LatticeExpression α → L
  | atom a => f a
  | sup x y => x.eval f ⊔ y.eval f
  | inf x y => x.eval f ⊓ y.eval f
def everyAtom (q : α → Prop) : LatticeExpression α → Prop
  | atom a => q a
  | sup x y => x.everyAtom q ∧ y.everyAtom q
  | inf x y => x.everyAtom q ∧ y.everyAtom q
end LatticeExpression
end LinearSystems.Coordinates
end

-- Project 11 · P.M56484 · lines 7–9, 15–17, 121
section
open scoped NNReal BigOperators
namespace PrimeGeometry
inductive Constraint (ι V : Type)
  | t (z : V) (T : Finset ι) (θ : ℝ)
  | c (ω : ι → ℝ≥0) (γ : ℝ)
end PrimeGeometry
end

-- Project 11 · P.M62496 · lines 7–10, 14, 18–25, 34, 44–53, 69
section
namespace LinearSystems.Coordinates.WittCoordinates
open MvPolynomial

variable (p : ℕ) {ι : Type} {dep : ι → ℕ}
def dualIndexWeight (ω : ι → ℝ) (a : WittMultiIndex dep) : ℝ := Finsupp.weight (fun β => ω β.1.1 / (p : ℝ) ^ β.1.2) a
section
variable (dep) (K : Type) [CommRing K]
def dualWeightLE (ω : ι → ℝ) (γ : ℝ) : Submodule K (CoordPolynomial K dep) := restrictSupport K {a | dualIndexWeight p ω a ≤ γ}
def dualWeightLT (ω : ι → ℝ) (γ : ℝ) : Submodule K (CoordPolynomial K dep) := restrictSupport K {a | dualIndexWeight p ω a < γ}
def dualWeightGE (ω : ι → ℝ) (γ : ℝ) : Submodule K (CoordPolynomial K dep) := restrictSupport K {a | γ ≤ dualIndexWeight p ω a}
end

variable {p} [Fact p.Prime] {K : Type} [Field K] {E : Type} [Ring E] [Algebra K E]
variable [DecidableEq ι]
variable (p K dep) in
structure WittDualityData [Fintype ι] (π : ∀ N : ℝ, CoordPolynomial K dep →ₗ[K] TruncatedDual p dep K N) (e : (ι → ℤ) → CoordPolynomial K dep) : Prop where
  surj : ∀ N : ℝ, N ≤ p → Function.Surjective (π N)
  ker : ∀ N : ℝ, N ≤ p → LinearMap.ker (π N) = dualWeightGE p dep K 1 N
  point_constant : ∀ z, constantCoeff (e z) = 1
  map_point : ∀ N : ℝ, N ≤ p → ∀ z (T : Finset ι) (θ : ℝ),
    ((dualWeightLE p dep K (indicatorWeight T) θ).map (LinearMap.mulLeft K (e z))).map (π N) =
      truncatedAnnihilator p dep K N (translatedWeightAbove dep K (integerWittPoint p K z) (indicatorWeight T) θ)
  map_weight : ∀ N : ℝ, N ≤ p → ∀ τ : ι → ℝ, (∀ l, 0 ≤ τ l) → ∀ γ : ℝ,
    (dualWeightGE p dep K τ γ).map (π N) = truncatedAnnihilator p dep K N (weightBelow p dep K τ γ)
end LinearSystems.Coordinates.WittCoordinates
end

open scoped NNReal BigOperators
open LinearSystems.Coordinates.GaussianGrid LinearSystems.Coordinates.WittCoordinates

-- Project 11 · P.M31216 · lines 10–15, 19–29, 42–53, 60–113, 123–154
section
open Filter MeasureTheory
open scoped NNReal BigOperators
namespace PrimeGeometry.Estimates
open LinearSystems LinearSystems.ValuedSpace LinearSystems.SubmoduleModel
open LinearSystems.Coordinates (LatticeExpression)
section Blocks
variable (p : ℕ) [Fact p.Prime] {B : Type} [Fintype B] [DecidableEq B]
structure ModelWithTails (Ω : ValuedSpace.{0} (PrimeFieldClosure p)) (j : B → ℕ) (κ : ℝ) extends GaussianModel p Ω j κ where
  Ξ : B → ℝ → Ω.Sub Unit
  respects_cells : ∀ β c, C.RespectsCells (Ξ β c)
  inf_le : ∀ β a a', C.cell {ω | a ≤ (ω β).1} ⊓ Y (Pi.single β (p ^ j β)) (Pi.single β 1) 0 a' ≤ Ξ β (a + a')
  tail : ∀ β (E : Set (PairSample B)) (c s : ℝ), MeasurableSet E → 0 ≤ s →
    (∀ ω ∈ E, (ω β).1 + (j β * (ω β).1 + (ω β).2) / (j β + 1) + s ≤ c) →
    subspaceLength (C.cell E ⊓ Ξ β c) ≤ Real.exp (-s ^ 2 / (4 * κ)) * C.ν.real E

variable {p} {j : B → ℕ} {Ω : ValuedSpace.{0} (PrimeFieldClosure p)} {κ : ℝ}
structure ApproximateLift (X : GaussianModel p Ω j κ) (P : BoxParameters) (η : ℝ) {N : ValuedSpace.{0} (PrimeFieldClosure p)} (G : GridProjections N (B → ℕ))
    (τ : (B → ℕ) → B → ℝ) (r : ℝ) where
  lift : Ω.Sub Unit → N.Sub Unit
  mono : Monotone lift
  lift_inf : ∀ S S', X.liftBase P ≤ S' → lift (S ⊓ S') = lift S ⊓ lift S'
  lift_restrict : ∀ S, lift (S ⊓ X.M P ⊔ X.liftBase P) = lift S
  length : ∀ S, subspaceLength (lift S) - (subspaceLength (S ⊓ X.M P) - subspaceLength (S ⊓ X.liftBase P)) ∈ Set.Icc 0 η
  respects_grid : ∀ S, X.C.RespectsCells S → G.IsGridStable (lift S)
  top : ∀ d, G.π d ≠ 0 → ∀ β, τ d β ≤ P.R + P.Δ + r
  le_lift : ∀ d, G.gridSpace {d} ≤ lift (X.C.cell (P.truncatedStrip ∩ {ω | ∀ β, |P.y ω β - τ d β| ≤ r}))
  lift_le : ∀ E, MeasurableSet E → lift (X.C.cell E) ≤ G.gridSpace {d | ∃ ω ∈ E ∩ P.truncatedStrip, ∀ β, |P.y ω β - τ d β| ≤ r}

end Blocks

section WeightedCoordinates
variable {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ}
def coordinateWeight (p : ℕ) (t : Coordinate dep → ℕ) (β : Coordinate dep) : ℝ := t β / (p : ℝ) ^ β.1.2
def weightedCoordinateSum (p : ℕ) (ω : ι → ℝ) (t : Coordinate dep → ℕ) : ℝ := ∑ β, ω β.1.1 * coordinateWeight p t β

structure GradedWittAction (p : ℕ) [Fact p.Prime] (dep : ι → ℕ) where
  N : ValuedSpace.{0} (PrimeFieldClosure p)
  G : GridProjections N (Coordinate dep → ℕ)
  ϱ : CoordPolynomial (PrimeFieldClosure p) dep →ₐ[PrimeFieldClosure p] N.toSubmoduleModel.endomorphismAlgebra
  ν : Coordinate dep → N.toSubmoduleModel.endomorphismAlgebra
  r : Coordinate dep → WittMultiIndex dep →₀ N.toSubmoduleModel.endomorphismAlgebra
  generator : ∀ β, ϱ (MvPolynomial.X β) = ν β + (r β).sum fun _ f => f
  generator_step : ∀ β t, ν β * G.π t = G.π (t + Pi.single β 1) * ν β
  remainder_step : ∀ β s t, r β s * G.π t = G.π (t + s) * r β s
  remainder_support : ∀ β, ∀ s ∈ (r β).support,
    (∀ β' ∈ s.support, β'.1.1 = β.1.1 ∧ β.1.2 < β'.1.2) ∧ dualIndexWeight p 1 s = 1 / (p : ℝ) ^ β.1.2
  commute : ∀ β β' s s', Commute (ν β) (ν β') ∧ Commute (ν β) (r β' s') ∧ Commute (r β s) (r β' s')

namespace GradedWittAction
variable (Z : GradedWittAction p dep)
def box (a a' : ℝ) : Z.N.Sub Unit := Z.G.gridSpace {t | ∀ β, a ≤ coordinateWeight p t β ∧ coordinateWeight p t β < a'}
def kernel (h : ℕ) : Z.N.Sub Unit :=
  Sub.comapEnd ((Finset.univ : Finset (Coordinate dep)).toList.map fun β => Z.ν β ^ (p ^ β.1.2 * h)).prod ⊥
structure CoefficientProjections (h : ℕ) where
  π : WittMultiIndex dep →₀ Z.N.toSubmoduleModel.endomorphismAlgebra
  degree : ∀ a t, π a * Z.G.π t ≠ 0 → ∀ l, dualIndexWeight p (indicatorWeight {l}) a = ∑ β ∈ coordinatesOverSlots dep {l}, coordinateWeight p t β
  linear : ∀ β a, dualIndexWeight p 1 a ≤ h →
    π a * Z.ϱ (MvPolynomial.X β) = if a β = 0 then 0 else π (a - Finsupp.single β 1)
  short : ∀ (H : Set (Coordinate dep → ℕ)) (S : Z.N.Sub Unit), (∀ t ∈ H, ∀ β, coordinateWeight p t β ≤ h) → S ≤ Z.G.gridSpace H →
    (∀ t ∈ H, S.mapEnd (π (Finsupp.equivFunOnFinite.symm t)) = ⊥) → subspaceLength S ≤ subspaceLength (Z.G.gridSpace H ⊓ Z.kernel h)
end GradedWittAction

variable {Ω : ValuedSpace.{0} (PrimeFieldClosure p)} {κ : ℝ}
structure PointedWittLift (X : GaussianModel p Ω (slotLevel dep) κ) (P : BoxParameters) (η : ℝ) (e : (ι → ℤ) → CoordPolynomial (PrimeFieldClosure p) dep)
    extends GradedWittAction p dep where
  L : ApproximateLift X P η G (coordinateWeight p) 3
  point : ∀ (z : ι → ℤ) (T : Finset (Coordinate dep)) t (c : ℝ), c ≤ ∑ β ∈ T, (P.A + P.Δ - 6 - coordinateWeight p t β) →
    (G.gridSpace {t}).mapEnd (ϱ (e z)) ≤ L.lift (X.Y (fun β => z β.1.1) (nonnegativeIndicator T) 0 c)
  last : ∀ β, ∃ f : Polynomial (PrimeFieldClosure p), f.coeff 0 = 1 ∧ ∀ t (c : ℝ), c ≤ P.A + P.Δ - 6 - coordinateWeight p t β →
    (G.gridSpace {t}).mapEnd (Polynomial.aeval (ν β ^ p ^ β.1.2) f) ≤ L.lift (X.Y (Pi.single β (p ^ β.1.2)) (Pi.single β 1) 0 c)

def originalAtom (X : GaussianModel p Ω (slotLevel dep) κ) (P : BoxParameters) : Constraint ι (ι → ℤ) → Ω.Sub Unit
  | .t z T θ => X.M P ⊓ X.Y (fun β => z β.1.1) (nonnegativeIndicator (coordinatesOverSlots dep T)) 0 ((coordinatesOverSlots dep T).card * P.A - θ * P.N) ⊔ X.boundarySpace P
  | .c ω γ => X.M P ⊓ X.Y 0 0 (fun β => ω β.1.1) (γ * P.N) ⊔ X.boundarySpace P
def PointedWittLift.liftedAtom {X : GaussianModel p Ω (slotLevel dep) κ} {P : BoxParameters} {η : ℝ} {e : (ι → ℤ) → CoordPolynomial (PrimeFieldClosure p) dep}
    (Z : PointedWittLift X P η e) : Constraint ι (ι → ℤ) → Z.N.Sub Unit
  | .t z T θ => (Z.G.gridSpace {t | ∑ β ∈ coordinatesOverSlots dep T, (coordinateWeight p t β - P.Δ + 6) ≤ θ * P.N}).mapEnd (Z.ϱ (e z)) ⊔
      Z.L.lift (X.boundarySpace P)
  | .c ω γ => Z.L.lift (originalAtom X P (.c ω γ))
def admissible : Constraint ι (ι → ℤ) → Prop
  | .t _ T _ => T.Nonempty
  | .c ω _ => ∀ l, ω l ≤ 1
end WeightedCoordinates

def boxParameters (b n : ℕ) (a e σ : ℝ) : BoxParameters :=
  ⟨n * a * σ, e / (2 * b) / (n * a) * σ, e / (2 * b) * (e / (2 * b) / (n * a) * σ), σ ^ 2, e / (2 * b), 1, (a - 1) * σ⟩
def gaussianMassConstant {ι : Type} [Fintype ι] (dep : ι → ℕ) (n : ℕ) (a e : ℝ) : ℝ :=
  (∏ β : Coordinate dep, Real.exp (-(n * a) ^ 2 / (2 * (β.1.2 + 1))) *
    ((e / (2 * Fintype.card (Coordinate dep))) ^ 2 / (n * a)) ^ 2 / (8 * (β.1.2 + 1))) / 2

structure ScaleConditions (b n : ℕ) (a e σ : ℝ) : Prop where
  blocks : 1 ≤ b
  order : 1 ≤ n
  tolerance : 0 < e ∧ e ≤ 1 / 4
  tail : 3 ≤ a ∧ 6 * (b : ℝ) ≤ Real.exp ((a - 1) ^ 2 / 4)
  large : 320 * (b : ℝ) ^ 3 * n * a / e ^ 2 ≤ σ

structure ScaledSetup (p : ℕ) [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (n : ℕ)
    (a e σ : ℝ) where
  depth : ∀ l, 0 < dep l ∧ dep l ≤ n
  sizes : ScaleConditions (Fintype.card (Coordinate dep)) n a e σ
  prime : σ ^ 3 ≤ p
  Ω : ValuedSpace.{0} (PrimeFieldClosure p)
  X : ModelWithTails p Ω (slotLevel dep) (σ ^ 2)
  E : (ι → ℤ) → CoordPolynomial (PrimeFieldClosure p) dep
  dist : ∃ π, WittDualityData p dep (PrimeFieldClosure p) π E
  Z : PointedWittLift X.toGaussianModel (boxParameters (Fintype.card (Coordinate dep)) n a e σ) (1 / (4 * σ)) E

def ForAllScaledModels (Q : ∀ (p : ℕ) [Fact p.Prime] (ι : Type) [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (n : ℕ)
    (a e σ : ℝ), ScaledSetup p dep n a e σ → ℝ → BoxParameters → Prop) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (ι : Type) [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (n : ℕ) (a e σ : ℝ)
    (S : ScaledSetup p dep n a e σ), Q p ι dep n a e σ S (Fintype.card (Coordinate dep)) (boxParameters (Fintype.card (Coordinate dep)) n a e σ)

end PrimeGeometry.Estimates
end

-- Project 11 · P.M52671 · lines 11–17
section
namespace LinearSystems.Coordinates.GaussianGrid
open ValuedSpace SubmoduleModel

def leafCount {α : Type} : LatticeExpression α → ℕ
  | .atom _ => 1
  | .sup x y => leafCount x + leafCount y
  | .inf x y => leafCount x + leafCount y
end LinearSystems.Coordinates.GaussianGrid
end

-- Project 11 · P.M57609 · lines 3–8, 33–41, 51–62, 107, 130
section
open Filter MeasureTheory
open scoped NNReal BigOperators
namespace PrimeGeometry.Estimates
open LinearSystems LinearSystems.ValuedSpace LinearSystems.SubmoduleModel
open LinearSystems.Coordinates (LatticeExpression)
def LiftLengthInput : Prop := ∀ (p : ℕ) [Fact p.Prime] (B : Type) [Fintype B] [DecidableEq B] (j : B → ℕ)
  (Ω N : ValuedSpace.{0} (PrimeFieldClosure p)) (κ η r : ℝ) (X : GaussianModel p Ω j κ) (P : BoxParameters) (G : GridProjections N (B → ℕ)) (τ : (B → ℕ) → B → ℝ)
  (L : ApproximateLift X P η G τ r) (S S' : Ω.Sub Unit), S ≤ X.M P →
  (X.liftBase P ≤ S → X.liftBase P ≤ S' → S' ≤ X.M P → |ValuedLattice.rel S S' - ValuedLattice.rel (L.lift S) (L.lift S')| ≤ η ∧
    ValuedLattice.rel (L.lift (S ⊔ S')) (L.lift S ⊔ L.lift S') ≤ 2 * η) ∧
  (S' ≤ S → subspaceLength (L.lift S) - subspaceLength (L.lift S') ≤ subspaceLength S - subspaceLength S' + η)
def ScaleInequalities : Prop := ∀ (b n : ℕ) (a e σ : ℝ) (P : BoxParameters), ScaleConditions b n a e σ → P = boxParameters b n a e σ →
  80 * b ≤ P.Δ ∧ 8 * P.Δ ≤ P.N ∧ 2 * b * P.Δ = e * P.N ∧ 24 * P.N ≤ σ ∧ 3 * σ ≤ P.A ∧ 8 * b * (P.A * P.N) ≤ σ ^ 2 ∧
    1000 * b * n ≤ σ ∧ b * (P.R + P.Δ + 2) < σ ^ 3
def LiftWeights : Prop := ForAllScaledModels fun p _ ι _ _ _ _ _ e _ S _ P => S.X.liftBase P ≤ S.X.boundarySpace P ∧ S.X.boundarySpace P ≤ S.X.M P ∧
  S.Z.G.gridSpace {t | (1 + e) * P.N ≤ weightedCoordinateSum p 1 t} ≤ S.Z.L.lift (S.X.boundarySpace P) ∧
  S.Z.L.lift (S.X.boundarySpace P) ≤ S.Z.G.gridSpace {t | (1 - e) * P.N ≤ weightedCoordinateSum p 1 t} ∧
  ∀ (ω : ι → ℝ≥0) (γ : ℝ), (∀ l, ω l ≤ 1) → S.Z.L.lift (originalAtom S.X.toGaussianModel P (.c ω γ)) ≤
    S.Z.G.gridSpace {t | (γ - e) * P.N ≤ weightedCoordinateSum p (fun l => ω l) t ∨ (1 - e) * P.N ≤ weightedCoordinateSum p 1 t}
def LiftThresholds : Prop := ForAllScaledModels fun _ _ _ _ _ _ _ _ _ σ S b P => ∀ z T (θ : ℝ), T.Nonempty →
  S.Z.liftedAtom (.t z T θ) ≤ S.Z.L.lift (originalAtom S.X.toGaussianModel P (.t z T θ)) ∧
    ValuedLattice.rel (S.Z.L.lift (originalAtom S.X.toGaussianModel P (.t z T θ))) (S.Z.liftedAtom (.t z T θ)) ≤ (18 / 5 * b + 3 / 4) / σ
def LiftedWordBound : Prop := ForAllScaledModels fun _ _ ι _ _ _ _ _ _ σ S b P => ∀ K : LatticeExpression (Constraint ι (ι → ℤ)), K.everyAtom admissible →
  (S.X.boundarySpace P ≤ K.eval (originalAtom S.X.toGaussianModel P) ∧ K.eval (originalAtom S.X.toGaussianModel P) ≤ S.X.M P) ∧
  K.eval S.Z.liftedAtom ≤ S.Z.L.lift (K.eval (originalAtom S.X.toGaussianModel P)) ∧
    ValuedLattice.rel (S.Z.L.lift (K.eval (originalAtom S.X.toGaussianModel P))) (K.eval S.Z.liftedAtom) ≤ leafCount K * (5 * b / σ)
def WordBoundInput : Prop := ScaleInequalities → LiftLengthInput → LiftWeights → LiftThresholds → LiftedWordBound
end PrimeGeometry.Estimates
end

end RationalAbcReading.LocalGeometry
