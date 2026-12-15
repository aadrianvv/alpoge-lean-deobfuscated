import RationalAbc.LocalEstimate.SlotProducts

/-!
# Data for assembling the single-slot approximations

Project 11, inputs to P.M83425. We keep the blocks and the Gaussian
model used for threshold extension. The further hypotheses below are
the spectral compatibility of the one-slot cuts, three cancellations
and the existence of eventual one-slot approximations for p ≠ 2.

The formulas for twisting a uniform sample, adding weights and fixing
a filtration when s ≤ t are proved here. So are the product formula
for the grid cell projections and commutation with those projections
under stability of both complementary cells.
-/

noncomputable section
open Filter MeasureTheory
open scoped NNReal BigOperators RationalAbcReading.Lifts.MetricCone
namespace RationalAbcReading.LocalGeometry.LinearSystems.Coordinates.GaussianGrid
open Sampling SubmoduleModel

-- P.M41338:18–21. Apply the length inequality first to the unit
-- and then to its inverse on the image to get the reverse inequality.
theorem length_mapEnd_unit {K : Type} [Field K] {M : ValuedSpace.{0} K}
    (u : M.toSubmoduleModel.endomorphismAlgebraˣ) {ι : Type} [Fintype ι] (S : M.Sub ι) :
    ValuedSpace.subspaceLength (M := M) (S.mapEnd u.1) = ValuedSpace.subspaceLength S := by
  refine le_antisymm (ValuedSpace.length_mapEnd_le u.1 S) ?_
  have h := ValuedSpace.length_mapEnd_le (M := M) u⁻¹.1 (S.mapEnd u.1)
  rwa [← Sub.mapEnd_mul, Units.inv_mul, Sub.mapEnd_one] at h

namespace GaussianModel
variable {B : Type} [Fintype B] [DecidableEq B] {p : ℕ} [Fact p.Prime] {j : B → ℕ}
  {M : ValuedSpace.{0} (PrimeFieldClosure p)} {κ : ℝ} (X : GaussianModel p M j κ)
  {E : Set (PairSample B)}

-- P.M50209:17–29
theorem commute_cell_of_stable (hE : MeasurableSet E) {φ : M.toSubmoduleModel.endomorphismAlgebra}
    (h : Stabilizes φ (X.C.cell E)) (h' : Stabilizes φ (X.C.cell Eᶜ)) : Commute φ (X.e E) := by
  have idem : X.e E * X.e E = X.e E := by
    rw [← X.cell_action.2.1 E E hE hE, Set.inter_self]
  have image : operatorImage (X.e E) = X.C.cell E := X.cell_action.2.2.2.1 E hE
  have compl : operatorImage (1 - X.e E) = X.C.cell Eᶜ := by
    rw [← X.cell_action.1, ← Set.union_compl_self E,
      X.cell_action.2.2.1 E _ hE hE.compl disjoint_compl_right, add_sub_cancel_left]
    exact X.cell_action.2.2.2.1 _ hE.compl
  exact commute_of_stable_images idem (image ▸ h) (compl ▸ h')

-- P.M50209:41–51
theorem cell_projector_list {σ : Type} {F : σ → Set (PairSample B)}
    (hF : ∀ β, MeasurableSet (F β)) (l : List σ) :
    X.e {ω | ∀ β ∈ l, ω ∈ F β} = (l.map fun β => X.e (F β)).prod := by
  induction l with
  | nil => simpa using X.cell_action.1
  | cons β l ih =>
    have measurable : MeasurableSet {ω | ∀ β ∈ l, ω ∈ F β} := by
      convert MeasurableSet.biInter (List.finite_toSet l).countable fun β _ => hF β using 1
      ext ω
      simp
    rw [List.map_cons, List.prod_cons, ← ih, ← X.cell_action.2.1 _ _ (hF β) measurable]
    exact congrArg _ (Set.ext fun ω => by simp)
end GaussianModel

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : PrimeModel p} {n : ℕ}
  {ζ : ResidueGeometry.ResidueFamily W n} {κ : ℝ}
  {σ : Type} [Fintype σ] [DecidableEq σ] {j : σ → ℕ}
  {E : σ × Bool → Sample → ZMod (p ^ n)}

structure GridInputs (ζ : ResidueGeometry.ResidueFamily W n) (κ : ℝ)
    (j : σ → ℕ) (E : σ × Bool → Sample → ZMod (p ^ n)) where
  blocks : BlockImages ζ κ j E
  modelInputs : blocks.ModelInputs
  spectral : SlotCalculus W.M
  -- The one-coordinate identity in P.M50209:61–69.
  cut_eq : ∀ β D i, spectral.cut (blocks.first β 0) p D i =
    modelInputs.model.e {ω | ⌊(ω β).1 * (p : ℝ) ^ D⌋ = i}
  -- P.M73559:211–212,228–229,260–261
  cancels_off : ∀ β w z {s t : σ → ℝ≥0}, s β = 0 →
    cancelsAlong (blocks.first β w) (twistedFiltration ζ j E z s t)
  distinct : ∀ {β β' : σ}, β ≠ β' → ∀ w w',
    cancelsAlong (blocks.first β w) (blocks.first β' w').up ∧
    cancelsAlong (blocks.first β w) (blocks.first β' w').down
  cancels_sum : ∀ β w {F : Set (σ → ℝ)}, MeasurableSet F →
    cancelsAt (blocks.first β w) (modelInputs.model.C.cell (pairSum ⁻¹' F))
  -- The conclusion of P.M64368:29–37 for each mapped block.
  eventual : p ≠ 2 → ∀ β, ∃ c : ℝ, ∀ᶠ D in atTop,
    Nonempty (SlotApproximation spectral (blocks.first β) D c)

namespace GridInputs
variable (d : GridInputs ζ κ j E)

-- P.M73559:134–147. A triangular shear permutes the joint sample space.
include d in
theorem uniform_twist (z : σ → ℤ) : UniformSample fun ω α => twistResidues z E α ω := by
  let shear : (σ → ℤ) → (σ × Bool → ZMod (p ^ n)) → σ × Bool → ZMod (p ^ n) := fun z x α =>
    if α.2 then x α else x α + z α.1 * x (α.1, true)
  have inv : ∀ z z' x, z + z' = 0 → shear z (shear z' x) = x := fun z z' x e => funext fun ⟨β, b⟩ => by
    have : (z β : ZMod (p ^ n)) + z' β = 0 := by rw [← Int.cast_add, ← Pi.add_apply, e, Pi.zero_apply, Int.cast_zero]
    cases b
    · simp only [shear, Bool.false_eq_true, ite_false, ite_true]
      rw [add_assoc, ← add_mul, add_comm (z' β : ZMod (p ^ n)), this, zero_mul, add_zero]
    · simp [shear]
  let e : (σ × Bool → ZMod (p ^ n)) ≃ (σ × Bool → ZMod (p ^ n)) :=
    ⟨shear z, shear (-z), fun x => inv _ _ x (neg_add_cancel z), fun x => inv _ _ x (add_neg_cancel z)⟩
  have eq : (fun ω α => twistResidues z E α ω) = fun ω => e (fun α => E α ω) := by
    funext ω ⟨β, b⟩
    cases b <;> simp [twistResidues, e, shear]
  rw [eq]
  obtain ⟨⟨I, hI⟩, h⟩ := d.blocks.uniform
  refine ⟨⟨I, fun _ _ he => congrArg e (hI he)⟩, fun c => ?_⟩
  simp only [← e.eq_symm_apply]
  exact h (e.symm c)

-- P.M73559:171–177. The equality is tested at each digit of each pair.
include d in
theorem twist_add (z : σ → ℤ) (s t s' t' : σ → ℝ≥0) :
    twistedFiltration ζ j E z (s + s') (t + t') =
      twistedFiltration ζ j E z s t ⊞₂ twistedFiltration ζ j E z s' t' := by
  unfold twistedFiltration
  rw [← d.blocks.linear.add _ _ _ (d.uniform_twist z)]
  refine congrArg _ (funext fun q => ?_)
  simp only [pairedWeights, Pi.add_apply]
  split_ifs <;> simp

-- Recover the identity at P.M73559:309 from the model's fix clause.
include d in
theorem twist_fixed (z : σ → ℤ) {s t : σ → ℝ≥0} (h : s ≤ t) :
    twistedFiltration ζ j E z s t = twistedFiltration ζ j E 0 s t := by
  refine LatticeFiltration.ext (funext fun a => ?_)
  rw [← d.modelInputs.Y_eq, ← d.modelInputs.Y_eq, d.modelInputs.model.fix z s t a h]

theorem first_cell (β : σ) (a : ℝ) :
    d.modelInputs.model.C.cell {ω | a ≤ (ω β).1} = (d.blocks.first β 0).up.step a := by
  have value : weightedSum (Pi.single β 1) 0 = fun ω : PairSample σ => (ω β).1 := by
    funext ω
    rw [weightedSum, Finset.sum_eq_single_of_mem β (Finset.mem_univ _)]
    · simp
    · intro γ _ h
      simp [Pi.single_eq_of_ne h]
  have h := d.modelInputs.model.zero_eq_cell (Pi.single β 1) 0 a
  rw [d.modelInputs.Y_eq, d.modelInputs.single_twist, Pi.zero_apply, Int.cast_zero, value] at h
  exact h.symm

-- P.M73559:167–169. At zero twist the paired weight is precisely
-- the second selector. The model's fix law covers all other twists.
theorem second_twist (z : σ → ℤ) (β : σ) :
    twistedFiltration ζ j E z 0 (Pi.single β 1) = (d.blocks.second β).up := by
  have zero : twistResidues 0 E = E := by
    funext ⟨γ, b⟩
    cases b <;> simp [twistResidues]
  have weights : pairedWeights n j 0 (Pi.single β 1) =
      Selectors.levelSelector n (β, true) (j β + 1) := by
    funext ⟨⟨γ, b⟩, i⟩
    cases b <;> by_cases e : γ = β <;> simp [pairedWeights, Selectors.levelSelector, e]
  rw [d.twist_fixed z (s := 0) (t := Pi.single β 1) (fun _ => bot_le)]
  change ζ (twistResidues 0 E) (pairedWeights n j 0 (Pi.single β 1)) = _
  rw [zero, weights]
  exact (d.blocks.coordinate_up (β, true)).symm

theorem second_cell (β : σ) (a : ℝ) :
    d.modelInputs.model.C.cell {ω | a ≤ (ω β).2} = (d.blocks.second β).up.step a := by
  have value : weightedSum 0 (Pi.single β 1) = fun ω : PairSample σ => (ω β).2 := by
    funext ω
    rw [weightedSum, Finset.sum_eq_single_of_mem β (Finset.mem_univ _)]
    · simp
    · intro γ _ h
      simp [Pi.single_eq_of_ne h]
  have h := d.modelInputs.model.zero_eq_cell 0 (Pi.single β 1) a
  rw [d.modelInputs.Y_eq, d.second_twist, value] at h
  exact h.symm

-- The last step of P.M50209:60–72. The spectral and cell projections
-- must agree at each individual cut. Intersections give the full box.
theorem floor_product (D : ℕ) (k : σ → ℤ) :
    d.modelInputs.model.e (GaussianModel.floorCell (p := p) D k) =
      orderedProduct fun β => d.spectral.cut (d.blocks.first β 0) p D (k β) := by
  have meas : ∀ β, MeasurableSet {ω : PairSample σ | ⌊(ω β).1 * (p : ℝ) ^ D⌋ = k β} := fun β => by
    exact ((measurable_pi_apply β).fst.mul_const _).floor (measurableSet_singleton _)
  simp only [d.cut_eq]
  rw [orderedProduct, ← d.modelInputs.model.cell_projector_list meas]
  exact congrArg _ (Set.ext fun ω => by simp [GaussianModel.floorCell])
end GridInputs
end RationalAbcReading.LocalGeometry.LinearSystems.Coordinates.GaussianGrid
