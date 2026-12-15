import RationalAbc.LocalEstimate.ScaleCompatibility
import RationalAbc.LocalEstimate.RelativeCells
import RationalAbc.LocalEstimate.Congruence

/-!
# Matching the discrete and Gaussian evaluations

A finite intersection of measurable events becomes a meet of cells.
A finite union becomes a join. The envelope requires each pair to sum
to at least A and each second coordinate to be nonnegative. The boundary
allows overflow on one diagonal or in the total of the second coordinates.

The crucial identity for a single weighted step follows by lifting
the residue value to an integer, moving the weights to their selected
levels and using the Gaussian evaluation law. The formulas for both
types of atom then follow from the common envelope and boundary.

Project 11, P.M04007. The proof uses the explicit Y_eq law where the
source unfolds the full model. The final congruence argument uses the
existing truncated Witt polynomial lemmas in the local estimate.
-/

noncomputable section
namespace RationalAbcReading.LocalGeometry
open LinearSystems.Coordinates.GaussianGrid

-- Project 11 · P.M41727 · lines 40–42 and 83–92

namespace LinearSystems.Coordinates
namespace LatticeExpression
variable {α β γ : Type}
variable {L : Type*} [Lattice L] (f : α → L)
@[simp] theorem eval_atom (a : α) : (atom a).eval f = f a := rfl
@[simp] theorem eval_sup (x y : LatticeExpression α) : (x ⊔ y).eval f = x.eval f ⊔ y.eval f := rfl
@[simp] theorem eval_inf (x y : LatticeExpression α) : (x ⊓ y).eval f = x.eval f ⊓ y.eval f := rfl
theorem eval_joinList_le {x₀ : LatticeExpression α} {l : List (LatticeExpression α)} {b : L} :
    (joinList x₀ l).eval f ≤ b ↔ x₀.eval f ≤ b ∧ ∀ x ∈ l, x.eval f ≤ b := by
  induction l with
  | nil => simp [joinList]
  | cons y l ih => simp only [joinList, List.foldr_cons, eval, sup_le_iff, List.forall_mem_cons] at ih ⊢; tauto
theorem le_eval_meetList {x₀ : LatticeExpression α} {l : List (LatticeExpression α)} {b : L} :
    b ≤ (meetList x₀ l).eval f ↔ b ≤ x₀.eval f ∧ ∀ x ∈ l, b ≤ x.eval f := by
  induction l with
  | nil => simp [meetList]
  | cons y l ih => simp only [meetList, List.foldr_cons, eval, le_inf_iff, List.forall_mem_cons] at ih ⊢; tauto
end LatticeExpression
end LinearSystems.Coordinates


open scoped NNReal
namespace PrimeGeometry.ResidueEvaluation
open LinearSystems
open LinearSystems.Coordinates (LatticeExpression LocalScales)
open LinearSystems.Coordinates.GaussianGrid (GaussianData twistResidues pairedWeights slotLevel weightedSum pairSum PairSample nonnegativeIndicator coordinatesOverSlots BoxParameters GaussianModel measurable_pairSum)

namespace ScaleComparison

section Finite
variable {Ω L B : Type} [MeasurableSpace Ω] [CompleteValuedLattice L] (C : MeasureLattice Ω L) {F : B → Set Ω}

theorem cell_biInter (hF : ∀ β, MeasurableSet (F β)) (t : Finset B) :
    C.cell (⋂ β ∈ t, F β) = t.inf fun β => C.cell (F β) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using C.cellUniv
  | insert β t _ ih =>
    rw [Finset.set_biInter_insert,
      C.cellInter _ _ (hF β) (t.measurableSet_biInter fun β _ => hF β), ih, Finset.inf_insert]

theorem cell_biUnion (hF : ∀ β, MeasurableSet (F β)) (t : Finset B) :
    C.cell (⋃ β ∈ t, F β) = t.sup fun β => C.cell (F β) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using C.cell_empty
  | insert β t _ ih =>
    rw [Finset.set_biUnion_insert,
      C.cellUnion _ _ (hF β) (t.measurableSet_biUnion fun β _ => hF β), ih, Finset.sup_insert]

variable [Fintype B]

theorem le_cell_forall (hF : ∀ β, MeasurableSet (F β)) {S : L} :
    S ≤ C.cell {ω | ∀ β, ω ∈ F β} ↔ ∀ β, S ≤ C.cell (F β) := by
  have e : {ω | ∀ β, ω ∈ F β} = ⋂ β ∈ Finset.univ, F β := by ext ω; simp
  rw [e, cell_biInter C hF]
  simp

theorem cell_exists_le (hF : ∀ β, MeasurableSet (F β)) {S : L} :
    C.cell {ω | ∃ β, ω ∈ F β} ≤ S ↔ ∀ β, C.cell (F β) ≤ S := by
  have e : {ω | ∃ β, ω ∈ F β} = ⋃ β ∈ Finset.univ, F β := by ext ω; simp
  rw [e, cell_biUnion C hF]
  simp
end Finite

section PairCoordinates
variable {B : Type} [Fintype B] [DecidableEq B] (β : B) (ω : PairSample B)

theorem weightedSum_diagonal : weightedSum (Pi.single β 1) (Pi.single β 1) ω = pairSum ω β := by
  simp [weightedSum, pairSum, Pi.single_apply, apply_ite NNReal.toReal, Finset.sum_add_distrib]

theorem weightedSum_second : weightedSum 0 (Pi.single β 1) ω = (ω β).2 := by
  simp [weightedSum, Pi.single_apply, apply_ite NNReal.toReal]

theorem measurableSet_diagonal (a : ℝ) : MeasurableSet {ω : PairSample B | a ≤ pairSum ω β} :=
  measurableSet_le measurable_const ((measurable_pi_apply β).comp measurable_pairSum)

theorem measurableSet_second : MeasurableSet {ω : PairSample B | 0 ≤ (ω β).2} :=
  measurableSet_le measurable_const (by fun_prop)
end PairCoordinates

section Blocks
variable {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ}

theorem activeDigitCount_eq (T : Finset ι) : activeDigitCount dep T = (coordinatesOverSlots dep T).card := by
  unfold activeDigitCount coordinatesOverSlots Digit.slot
  congr 1
  exact Finset.filter_congr_decidable _ _ _

theorem le_eval_envelope {L : Type} [Lattice L] (s : LocalScales) {V : Type} [Zero V] (f : WeightedStep dep V → L)
    (hB : Nonempty (Digit dep)) (S : L) :
    S ≤ (LocalScales.envelope dep s (V := V)).eval f ↔ ∀ β, S ≤ (LocalScales.digitWindow dep s β).eval f := by
  have hmem : ∀ β : Digit dep, β ∈ (Finset.univ : Finset (Digit dep)).toList :=
    fun β => Finset.mem_toList.2 (Finset.mem_univ β)
  unfold LocalScales.envelope
  split
  next h =>
    have := hmem hB.some
    rw [h] at this
    exact absurd this List.not_mem_nil
  next β₀ l h =>
    rw [LatticeExpression.le_eval_meetList]
    simp only [List.forall_mem_map]
    constructor
    · rintro ⟨h0, hl⟩ β
      have hβ := hmem β
      rw [h] at hβ
      rcases List.mem_cons.1 hβ with rfl | hβ
      exacts [h0, hl β hβ]
    · intro H
      exact ⟨H β₀, fun β _ => H β⟩
end Blocks

section Atoms
variable {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ} {p : ℕ} [Fact p.Prime] [NeZero p]
  {W : Sampling.PrimeModel p} {n : ℕ} {ζ : ResidueGeometry.ResidueFamily W n} {κ : ℝ}

omit [Fact p.Prime] in
theorem shear_eq_twist (y : ι → ZMod (p ^ n)) (E : ResidueLabel dep → Sampling.Sample → ZMod (p ^ n)) :
    shear dep y E = twistResidues (fun β : Digit dep => ((y β.1.1).val : ℤ)) E := by
  funext ⟨β, b⟩
  cases b
  · change E (β, false) + y β.1.1 • E (β, true) =
      E (β, false) + (((y β.1.1).val : ℤ) : ZMod (p ^ n)) • E (β, true)
    rw [Int.cast_natCast, ZMod.natCast_zmod_val]
  · rfl

theorem digitWeights_eq_paired (s t : Digit dep → ℝ≥0) : digitWeights dep (n := n) s t = pairedWeights n (slotLevel dep) s t := rfl

variable {E : ResidueLabel dep → Sampling.Sample → ZMod (p ^ n)} (d : GaussianData ζ κ (slotLevel dep) E) (σ : ℝ)

include d in
theorem residueStep_eq_Y (x : WeightedStep dep (ι → ZMod (p ^ n))) : residueStep ζ E σ x =
    d.gaussianModel.Y (fun β => ((x.y β.1.1).val : ℤ)) x.s x.t (x.β * σ) := by
  unfold residueStep
  rw [shear_eq_twist, digitWeights_eq_paired, d.Y_eq]
  rfl

theorem residueStep_zero (s t : Digit dep → ℝ≥0) (c : ℝ) :
    residueStep ζ E σ ⟨0, s, t, c⟩ = d.gaussianModel.C.cell {ω | c * σ ≤ weightedSum s t ω} := by
  rw [residueStep_eq_Y d, ← d.gaussianModel.zero_eq_cell]
  congr 1
  funext β
  simp

theorem diagonalStep_cell (β : Digit dep) (α : ℝ) :
    residueStep ζ E σ (LocalScales.diagonalStep dep β α) = d.gaussianModel.C.cell {ω | α * σ ≤ pairSum ω β} := by
  simp only [LocalScales.diagonalStep, residueStep_zero d, weightedSum_diagonal]

theorem secondStep_cell (β : Digit dep) :
    residueStep ζ E σ ⟨0, 0, Pi.single β 1, 0⟩ = d.gaussianModel.C.cell {ω | 0 ≤ (ω β).2} := by
  simp only [residueStep_zero d, weightedSum_second, zero_mul]

variable {σ} {s : LocalScales} {P : BoxParameters} (hB : Nonempty (Digit dep)) (hA : P.A = s.A * σ)
  (hN : P.N = s.N * σ) (hΔ : P.Δ = s.ε * P.N)
include hB hA in
theorem eval_envelope : (LocalScales.envelope dep s (V := ι → ZMod (p ^ n))).eval (residueStep ζ E σ) = d.gaussianModel.M P := by
  refine eq_of_forall_le_iff fun S => ?_
  have cell := le_cell_forall d.gaussianModel.C (S := S)
    fun β => (measurableSet_diagonal (B := Digit dep) β P.A).inter (measurableSet_second β)
  simp only [d.gaussianModel.C.cellInter _ _ (measurableSet_diagonal _ _) (measurableSet_second _), le_inf_iff] at cell
  refine Iff.trans ?_ cell.symm
  rw [le_eval_envelope s _ hB]
  simp only [LocalScales.digitWindow, LatticeExpression.eval_inf, LatticeExpression.eval_atom, le_inf_iff, diagonalStep_cell d, secondStep_cell d, hA]

include hB hA hN hΔ
theorem eval_boundary : (LocalScales.boundaryWord dep s (V := ι → ZMod (p ^ n))).eval (residueStep ζ E σ) = d.gaussianModel.boundarySpace P := by
  have hDiagonalMeasurable : MeasurableSet {ω : PairSample (Digit dep) | ∃ β, P.A + P.Δ ≤ pairSum ω β} := by
    rw [Set.ofPred_exists]
    exact .iUnion fun β => measurableSet_diagonal β _
  have hTotalMeasurable : MeasurableSet {ω : PairSample (Digit dep) | P.N ≤ ∑ β, (ω β).2} :=
    measurableSet_le measurable_const (by fun_prop)
  have cut : residueStep ζ E σ (LocalScales.weightStep dep s 1 1) = d.gaussianModel.C.cell {ω | P.N ≤ ∑ β, (ω β).2} := by
    simp only [LocalScales.weightStep, residueStep_zero d, one_mul, hN]
    congr 1
    ext ω
    simp [weightedSum]
  have scale : (s.A + s.ε * s.N) * σ = P.A + P.Δ := by rw [hΔ, hA, hN]; ring
  rw [LocalScales.boundaryWord, LatticeExpression.eval_inf, eval_envelope d hB hA, GaussianModel.boundarySpace, BoxParameters.outerTail,
    d.gaussianModel.C.cellInter _ _ P.measurable_outerRegion (hDiagonalMeasurable.union hTotalMeasurable),
    d.gaussianModel.C.cellUnion _ _ hDiagonalMeasurable hTotalMeasurable]
  refine congrArg _ (eq_of_forall_ge_iff fun S => ?_)
  rw [sup_le_iff, and_comm]
  refine Iff.trans ?_ (and_congr_right'
    (cell_exists_le d.gaussianModel.C fun β => measurableSet_diagonal (B := Digit dep) β (P.A + P.Δ)).symm)
  simp only [LatticeExpression.eval_joinList_le, List.forall_mem_map, Finset.mem_toList, Finset.mem_univ,
    forall_const, LatticeExpression.eval_atom, diagonalStep_cell d, cut, scale]

theorem eval_point_constraint (z : ι → ZMod (p ^ n)) (T : Finset ι) (θ : ℝ) :
    (LocalScales.constraintWord dep s (.t z T θ)).eval (residueStep ζ E σ) =
      d.gaussianModel.M P ⊓ d.gaussianModel.Y (fun β => ((z β.1.1).val : ℤ)) (nonnegativeIndicator (coordinatesOverSlots dep T)) 0
        ((coordinatesOverSlots dep T).card * P.A - θ * P.N) ⊔ d.gaussianModel.boundarySpace P := by
  have weight :
      (fun β : Digit dep => if Digit.slot β ∈ T then (1 : ℝ≥0) else 0) = nonnegativeIndicator (coordinatesOverSlots dep T) := by
    funext β
    by_cases h : β.1.1 ∈ T <;> simp [nonnegativeIndicator, coordinatesOverSlots, Digit.slot, h]
  have scale : (activeDigitCount dep T * s.A - θ * s.N) * σ = (coordinatesOverSlots dep T).card * P.A - θ * P.N := by
    rw [activeDigitCount_eq, hA, hN]; ring
  simp only [LocalScales.constraintWord, LatticeExpression.eval_sup, LatticeExpression.eval_inf, LatticeExpression.eval_atom, eval_envelope d hB hA,
    eval_boundary d hB hA hN hΔ, residueStep_eq_Y d, LocalScales.pointStep, weight, scale]

theorem eval_weight_constraint (ω : ι → ℝ≥0) (γ : ℝ) :
    (LocalScales.constraintWord dep s (V := ι → ZMod (p ^ n)) (.c ω γ)).eval (residueStep ζ E σ) =
      d.gaussianModel.M P ⊓ d.gaussianModel.Y 0 0 (fun β => ω β.1.1) (γ * P.N) ⊔ d.gaussianModel.boundarySpace P := by
  simp only [LocalScales.constraintWord, LatticeExpression.eval_sup, LatticeExpression.eval_inf, LatticeExpression.eval_atom, eval_envelope d hB hA,
    eval_boundary d hB hA hN hΔ, LocalScales.weightStep, residueStep_zero d, d.gaussianModel.zero_eq_cell, Digit.slot, hN, mul_assoc]

end Atoms

section Mirror
variable {ι : Type} [Fintype ι] [DecidableEq ι] {p : ℕ} [Fact p.Prime] {dep : ι → ℕ} {n : ℕ}

theorem representative_modEq {m : ℕ} (hm : m ≤ n) (y : ℤ) :
    ((y : ZMod (p ^ n)).val : ℤ) ≡ y [ZMOD (p : ℤ) ^ m] := by
  unfold Int.ModEq
  rw [ZMod.val_intCast]
  push_cast
  exact Int.emod_emod_of_dvd y (pow_dvd_pow _ hm)

theorem translatedWeightAbove_residue (hDepth : ∀ l, dep l ≤ n) (y : ι → ℤ) (w : ι → ℝ) (θ : ℝ) :
    Coordinates.WittCoordinates.translatedWeightAbove dep (PrimeFieldClosure p)
        (Coordinates.WittCoordinates.integerWittPoint p (PrimeFieldClosure p) y) w θ =
      Coordinates.WittCoordinates.translatedWeightAbove dep (PrimeFieldClosure p)
        (Coordinates.WittCoordinates.integerWittPoint p (PrimeFieldClosure p)
          fun l => ((y l : ZMod (p ^ n)).val : ℤ)) w θ :=
  RationalAbcReading.LocalEstimate.translatedWeightAbove_eq fun l _ =>
    RationalAbcReading.LocalEstimate.truncate_integerWittPoint_eq
      (p := p) (S := PrimeFieldClosure p) (z := y)
      (z' := fun t => ((y t : ZMod (p ^ n)).val : ℤ)) (l := l) (n := dep l)
      (representative_modEq (hDepth l) (y l)).symm

variable (p dep) {V : Type} (N : ℝ)

end Mirror

end ScaleComparison

theorem scaleCompatibility : ScaleCompatibility :=
  ⟨fun d => ScaleComparison.eval_envelope d, fun d => ScaleComparison.eval_boundary d, fun d => ScaleComparison.eval_point_constraint d,
    fun d => ScaleComparison.eval_weight_constraint d, ScaleComparison.translatedWeightAbove_residue⟩

end PrimeGeometry.ResidueEvaluation

end RationalAbcReading.LocalGeometry
