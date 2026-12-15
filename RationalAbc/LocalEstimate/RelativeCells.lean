import RationalAbc.LocalEstimate.RelativeModel

/-!
# Gaussian cells used by the two lift inequalities

Reading of Alpöge–Anonymous–Claude, project 11. The cell length formula
turns a lattice calculation into a Gaussian probability. A symmetry that
fixes two cells also fixes their union and intersection. This allows
translation of a threshold while keeping the two comparison cells fixed.

The slab estimate is an input to the threshold argument. It concerns the
sum of first coordinates over a nonempty set, with variance parameter σ².
-/

noncomputable section

namespace RationalAbcReading.LocalGeometry

open LinearSystems.Coordinates.GaussianGrid LinearSystems.Coordinates.WittCoordinates

open LinearSystems.Coordinates (LatticeExpression)

-- Project 11 · P.M59107 · lines 8–46
section
open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
namespace LinearSystems.Coordinates.GaussianGrid
open ValuedSpace SubmoduleModel

variable {B : Type} [Fintype B]

instance (j : B → ℕ) (κ : ℝ) : IsProbabilityMeasure (gaussianPairs j κ) := by unfold gaussianPairs; infer_instance
theorem measurable_weightedSum (s t : B → ℝ≥0) : Measurable (weightedSum s t) := by
  unfold weightedSum
  fun_prop
theorem measurable_pairSum : Measurable (pairSum : PairSample B → B → ℝ) := by
  unfold pairSum
  fun_prop
private theorem measurableSet_forall {q : B → PairSample B → Prop} (h : ∀ β, MeasurableSet {ω | q β ω}) :
    MeasurableSet {ω | ∀ β, q β ω} := by
  rw [Set.ofPred_forall]
  exact MeasurableSet.iInter h
private theorem measurable_pairSum_apply (β : B) : Measurable fun ω : PairSample B => pairSum ω β := (measurable_pi_apply β).comp measurable_pairSum
namespace BoxParameters
variable (P : BoxParameters)
theorem measurable_outerRegion : MeasurableSet (P.outerRegion : Set (PairSample B)) :=
  measurableSet_forall fun β => (measurableSet_le measurable_const (measurable_pairSum_apply β)).inter
    (measurableSet_le measurable_const (by fun_prop : Measurable fun ω : PairSample B => (ω β).2))
theorem measurable_outerTail : MeasurableSet (P.outerTail : Set (PairSample B)) := by
  refine P.measurable_outerRegion.inter (.union ?_ (measurableSet_le measurable_const (by fun_prop)))
  rw [Set.ofPred_exists]
  exact MeasurableSet.iUnion fun β => measurableSet_le measurable_const (measurable_pairSum_apply β)
theorem measurable_uncutStrip : MeasurableSet (P.uncutStrip : Set (PairSample B)) :=
  measurableSet_forall fun β => (measurableSet_le measurable_const (measurable_pairSum_apply β)).inter
    (measurableSet_lt (measurable_pairSum_apply β) measurable_const)
theorem measurable_truncatedStrip : MeasurableSet (P.truncatedStrip : Set (PairSample B)) :=
  P.measurable_uncutStrip.inter <| measurableSet_forall fun β =>
    have h : Measurable fun ω : PairSample B => (ω β).2 := by fun_prop
    (measurableSet_le measurable_const h).inter (measurableSet_lt h measurable_const)
theorem measurable_y : Measurable (P.y : PairSample B → B → ℝ) := by
  unfold y
  fun_prop
end BoxParameters
end LinearSystems.Coordinates.GaussianGrid
end

-- Project 11 · P.M92652 · lines 8–12, 35–38, 153–154
section
open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
namespace LinearSystems.Coordinates.GaussianGrid.GaussianCells
open ValuedSpace SubmoduleModel
theorem sum_indicator {B : Type} [Fintype B] [DecidableEq B] (T : Finset B) (f : B → ℝ) :
    ∑ β, (nonnegativeIndicator T β : ℝ) * f β = ∑ β ∈ T, f β := by
  rw [← Finset.sum_subset (Finset.subset_univ T) fun β _ h => by simp [nonnegativeIndicator, h]]
  exact Finset.sum_congr rfl fun β h => by simp [nonnegativeIndicator, h]
theorem measurable_halfspace {B : Type} [Fintype B] (s t : B → ℝ≥0) (c : ℝ) :
    MeasurableSet {ω : PairSample B | c ≤ weightedSum s t ω} := measurableSet_le measurable_const (measurable_weightedSum s t)
end LinearSystems.Coordinates.GaussianGrid.GaussianCells
end

-- Project 11 · P.M89801 · lines 7–44, 65–67, 123–125
section
open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
namespace LinearSystems.Coordinates.GaussianGrid.GaussianCells
open ValuedSpace SubmoduleModel

section Fixed
variable {Ω L : Type} [MeasurableSpace Ω] [CompleteValuedLattice L] {C : MeasureLattice Ω L} {g : L ≃o L}
variable (C g) in
def FixedCell (E : Set Ω) : Prop := MeasurableSet E ∧ g (C.cell E) = C.cell E
theorem FixedCell.inter {E F : Set Ω} (hE : FixedCell C g E) (hF : FixedCell C g F) : FixedCell C g (E ∩ F) :=
  ⟨hE.1.inter hF.1, by rw [C.cellInter E F hE.1 hF.1, g.map_inf, hE.2, hF.2]⟩
theorem FixedCell.union {E F : Set Ω} (hE : FixedCell C g E) (hF : FixedCell C g F) : FixedCell C g (E ∪ F) :=
  ⟨hE.1.union hF.1, by rw [C.cellUnion E F hE.1 hF.1, g.map_sup, hE.2, hF.2]⟩
theorem FixedCell.iInter {B : Type} [Fintype B] {E : B → Set Ω} (h : ∀ β, FixedCell C g (E β)) : FixedCell C g (⋂ β, E β) := by
  rw [← Set.iInf_eq_iInter, ← Finset.inf_univ_eq_iInf]
  exact Finset.inf_induction ⟨.univ, by rw [Set.top_eq_univ, C.cellUniv, g.map_top]⟩ (fun _ a _ b => a.inter b)
    fun β _ => h β
theorem FixedCell.iUnion {B : Type} [Fintype B] {E : B → Set Ω} (h : ∀ β, FixedCell C g (E β)) : FixedCell C g (⋃ β, E β) := by
  rw [← Set.iSup_eq_iUnion, ← Finset.sup_univ_eq_iSup]
  exact Finset.sup_induction ⟨.empty, by rw [Set.bot_eq_empty, C.cell_empty, g.map_bot]⟩ (fun _ a _ b => a.union b)
    fun β _ => h β
end Fixed

section Samples
variable {B : Type} [Fintype B] [DecidableEq B]
theorem weightedSum_single_both (β : B) (ω : PairSample B) : weightedSum (Pi.single β 1) (Pi.single β 1) ω = pairSum ω β := by
  rw [weightedSum, Finset.sum_eq_single β (fun β' _ h => by simp [h]) (by simp)]
  simp [pairSum]
theorem weightedSum_single_second (β : B) (ω : PairSample B) : weightedSum 0 (Pi.single β 1) ω = (ω β).2 := by
  rw [weightedSum, Finset.sum_eq_single β (fun β' _ h => by simp [h]) (by simp)]
  simp
omit [DecidableEq B] in
theorem weightedSum_second (t : B → ℝ≥0) (ω : PairSample B) : weightedSum 0 t ω = ∑ β, t β * (ω β).2 := by simp [weightedSum]
omit [DecidableEq B] in
theorem weightedSum_first (s : B → ℝ≥0) (ω : PairSample B) : weightedSum s 0 ω = ∑ β, s β * (ω β).1 := by simp [weightedSum]

variable {p : ℕ} [Fact p.Prime] {j : B → ℕ} {Ω : ValuedSpace.{0} (PrimeFieldClosure p)} {κ : ℝ} (X : GaussianModel p Ω j κ) (P : BoxParameters)
theorem cell_length {E : Set (PairSample B)} (hE : MeasurableSet E) : subspaceLength (X.C.cell E) = (gaussianPairs j κ).real E := by
  rw [← X.law]
  exact X.C.valCell E hE
end Samples

end LinearSystems.Coordinates.GaussianGrid.GaussianCells
end

-- Project 11 · P.M87874 · lines 8–11, 68–71
section
open scoped ENNReal
namespace LinearSystems
universe u
namespace ValuedSpace
variable {R : Type} [CommRing R] {M : ValuedSpace.{u} R} {ι κ : Type} [Fintype ι] [Fintype κ]
theorem length_nonneg (A : M.Sub ι) : 0 ≤ subspaceLength A := ENNReal.toReal_nonneg
theorem length_mono {A B : M.Sub ι} (h : A ≤ B) : subspaceLength A ≤ subspaceLength B := length_strictMono.monotone h
end ValuedSpace
end LinearSystems
end

-- Project 11 · P.M07586 · lines 7–14, 54–57, 92–95, 103–105
section
open Filter Topology
namespace LinearSystems.Endomorphisms
universe u
open SubmoduleModel SubmoduleModel.Sub ValuedSpace

section Elements
variable {R : Type} [CommRing R] {M : SubmoduleModel.{u} R} {ι : Type} [Fintype ι]
theorem inf_comap_bot_of_injective {f : M.endomorphismAlgebra} (hf : Function.Injective f.1) (A : M.Sub ι) :
    A ⊓ comapEnd f ⊥ = ⊥ :=
  bot_unique fun _ hx => mem_bot2.2 <| funext fun i =>
    hf ((congrFun (mem_bot2.1 (mem_comapEnd.1 hx.2)) i).trans (map_zero f.1).symm)
end Elements

section Lengths
variable {R : Type} [CommRing R] {M : ValuedSpace.{u} R} {ι : Type} [Fintype ι]
theorem length_mapEnd_of_injective {f : M.toSubmoduleModel.endomorphismAlgebra} (hf : Function.Injective f.1) (S : M.Sub ι) :
    subspaceLength (M := M) (S.mapEnd f) = subspaceLength S := by
  rw [dim_eq_endo_add_ker f S, inf_comap_bot_of_injective hf, dim_bot, add_zero]
end Lengths
end LinearSystems.Endomorphisms
end

-- Project 11 · P.M57609 · lines 3–8, 42–43, 105–106, 130
section
open Filter MeasureTheory
open scoped NNReal BigOperators
namespace PrimeGeometry.Estimates
open LinearSystems LinearSystems.ValuedSpace LinearSystems.SubmoduleModel
open LinearSystems.Coordinates (LatticeExpression)
def SlabBound : Prop := ∀ (B : Type) [Fintype B] (j : B → ℕ) (σ c w : ℝ) (T : Finset B), 0 < σ → 0 ≤ w → T.Nonempty →
  (gaussianPairs j (σ ^ 2)).real {ω | c ≤ ∑ β ∈ T, (ω β).1 ∧ ∑ β ∈ T, (ω β).1 ≤ c + w} ≤ 2 / 5 * w / σ
def WeightBoundInput : Prop := ScaleInequalities → LiftWeights
def ThresholdBoundInput : Prop := ScaleInequalities → ShiftAndUnits → LiftLengthInput → SlabBound → LiftWeights → LiftThresholds
end PrimeGeometry.Estimates
end

end RationalAbcReading.LocalGeometry
