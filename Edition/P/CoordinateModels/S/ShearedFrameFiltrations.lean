/- Reading edition
Constructs paired gradings and a measure lattice from a frame, identifies weighted
filtration steps with measurable cells, and proves invariance and transport properties
under integer shears.
-/

module

public import P.CoordinateModels.G.GaussianScalingForOrthogonalRegions
public import P.CoordinateModels.A.AffineLineGradingsAndWittExpansions
import P.CoordinateModels.M.ModularEmbeddingConsequences
import P.Auxiliary.C.CellMeasurableSpace
import P.Auxiliary.S.SquareIntegrableFiltrationRealization

@[expose] public section

open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
set_option linter.unusedSectionVars false
noncomputable section
namespace AuxiliaryTheory.CoordinateModels.AuxiliaryEstimate
open FiniteRankModel SubmoduleModel
open MetricCone AuxiliaryTheory.PrimeCoordinates
variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResidueClosureModel p} {n : ℕ} {ζ : EffectiveMixedShimuraModelForm.PrimePowerCombination W n} {κ : ℝ}
  {σ : Type} [Fintype σ] [DecidableEq σ] {j : σ → ℕ} {E : σ × Bool → SampleDomain → ZMod (p ^ n)}

def shearFrame (z : σ → ℤ) (E : σ × Bool → SampleDomain → ZMod (p ^ n)) : σ × Bool → SampleDomain → ZMod (p ^ n)
  | (β, false) => E (β, false) + (z β : ZMod (p ^ n)) • E (β, true)
  | (β, true) => E (β, true)
def pairedLevelWeights (n : ℕ) (j : σ → ℕ) (s t : σ → ℝ≥0) : (σ × Bool) × Fin n → ℝ≥0 := fun q =>
  if (q.2 : ℕ) = j q.1.1 then (if q.1.2 then t q.1.1 else s q.1.1) else 0
def shearedFiltration (ζ : EffectiveMixedShimuraModelForm.PrimePowerCombination W n) (j : σ → ℕ) (E : σ × Bool → SampleDomain → ZMod (p ^ n)) (z : σ → ℤ) (s t : σ → ℝ≥0) : W.M.F :=
  ζ (shearFrame z E) (pairedLevelWeights n j s t)
private theorem shearedFiltration_eq (z : σ → ℤ) (s t : σ → ℝ≥0) : shearedFiltration ζ j E z s t = ζ (shearFrame z E) (pairedLevelWeights n j s t) := rfl

structure GaussianFiltrationData (ζ : EffectiveMixedShimuraModelForm.PrimePowerCombination W n) (κ : ℝ) (j : σ → ℕ) (E : σ × Bool → SampleDomain → ZMod (p ^ n)) where
  ex : IsAdmissibleZeta ζ κ
  lt : ∀ β, j β < n
  exists_uniform_multiplier_of_lifts : Uniform2 fun ω α => E α ω
  b : BlockData ζ κ j E

theorem second_line_hyp_opposite {m : ℕ} {Ω : FiniteRankModel.{0} (PrimeFieldClosure p)} (X : TorusOrbits m Ω κ) : Filtration2.IsOpposite (X.ζ (linearCombo (basisVector 1) (m + 1))) (X.ζ (hyp 1 1)) :=
  linePoint_full (p := p) (basisVector 1) ▸ (X.additionLawsExistIff.toIsModularEmbedding.compatible_line_pairs 1).of_equiv2 1

section ShearComplementarity
variable {m : ℕ}
private theorem admissible_span_singleton (v : LevelVector p m) : isTame (.span _ {v} : Condition p m) := .inl (Submodule.fg_span_singleton v)
private theorem admissible_hyp (l : ℕ) : isTame (hyp 1 l : Condition p m) := .inr (cofinite_hyp 1 l)
private theorem basisVector_mem_hyp_of_ne {l l' : ℕ} (ne : l ≠ l') : basisVector l ∈ (hyp 1 l' : Condition p m) :=
  Submodule.subset_span ⟨l, ne, rfl⟩
private theorem is_compl_span_add_smul_hyp (w : ZMod (p ^ (m + 1))) :
    IsCompl (.span _ {basisVector 0 + w • basisVector 1} : Condition p m) (hyp 1 0) := by
  obtain ⟨g, zero, off, -⟩ := exists_shear_diagonal (1 : LinearGroup p m) w
  have hHypEq : hyp g 0 = hyp 1 0 := congrArg (Submodule.span _) (Set.image_congr off)
  have := isCompl_span_hyp g 0
  rwa [zero, hHypEq] at this
end ShearComplementarity

namespace GaussianFiltrationData
variable (d : GaussianFiltrationData ζ κ j E)
def shearedGrading (β : σ) (z : ZMod (p ^ (j β + 1))) : GradingRep W.M := ((d.b.X β).slopeGrading z).map (d.b.size2 β)
def secondGrading (β : σ) : GradingRep W.M := GradingRep.map (d.b.size2 β) ⟨_, _, second_line_hyp_opposite (d.b.X β)⟩
structure RoundedOppositePair (C : MeasureLattice (logT σ) (W.M.Sub Unit)) : Prop where
  cell_up_fst : ∀ β a, C.cell {ω | a ≤ (ω β).1} = (d.shearedGrading β 0).up.step a
  cell_down_fst : ∀ β a, C.cell {ω | a ≤ -(ω β).1} = (d.shearedGrading β 0).down2.step a
  cell_up_snd : ∀ β a, C.cell {ω | a ≤ (ω β).2} = (d.secondGrading β).up.step a
  cellStep : ∀ β a, C.cell {ω | a ≤ -(ω β).2} = (d.secondGrading β).down2.step a
  eval_pairing_cancels : ∀ S, (∀ β, (d.shearedGrading β 0).IsCellSplit S ∧ (d.secondGrading β).IsCellSplit S) → C.IsCellSplit S

private abbrev Z (β : σ) (N : Condition p (j β)) : W.M.F := mapFilt (d.b.size2 β) ((d.b.X β).ζ N)

private theorem sheared_grading_up (β : σ) (w : ZMod (p ^ (j β + 1))) :
    (d.shearedGrading β w).up = d.Z β (.span _ {basisVector 0 + w • basisVector 1}) := by
  rw [← linePoint_full]
  exact congrArg (mapFilt (d.b.size2 β)) ((d.b.X β).slope_grading_up w)
private theorem sheared_grading_zero_up (β : σ) : (d.shearedGrading β 0).up = d.Z β (.span _ {basisVector 0}) := by
  rw [sheared_grading_up, zero_smul, add_zero]
private theorem shearedGrading_down (β : σ) (w : ZMod (p ^ (j β + 1))) : (d.shearedGrading β w).down2 = d.Z β (hyp 1 0) := rfl
private theorem secondGrading_up (β : σ) : (d.secondGrading β).up = d.Z β (.span _ {basisVector 1}) := by
  rw [← linePoint_full]
  rfl
private theorem secondGrading_down (β : σ) : (d.secondGrading β).down2 = d.Z β (hyp 1 1) := rfl

private theorem map_cancelsOnSteps {β : σ} {A A' N : Condition p (j β)} (o : Filtration2.IsOpposite ((d.b.X β).ζ A) ((d.b.X β).ζ A'))
    (h : Filtration2.CancelsOnSteps ((d.b.X β).ζ A) ((d.b.X β).ζ A') ((d.b.X β).ζ N)) :
    Filtration2.CancelsOnSteps (d.Z β A) (d.Z β A') (d.Z β N) := by
  refine ((FiniteRankModel.isoTransfer_equiv _ _ o).compatible_iff_inner_add_eq_zero _).2 ?_
  rw [FiniteRankModel.inner_isoTransfer, FiniteRankModel.inner_isoTransfer]
  exact (o.compatible_iff_inner_add_eq_zero _).1 h

private theorem cancelsOnSteps_of_distinct_blocks {β β' : σ} (ne : β ≠ β') {A A' : Condition p (j β)} {N : Condition p (j β')} (hA : isTame A)
    (hA' : isTame A') (hN : isTame N) (o : Filtration2.IsOpposite (d.Z β A) (d.Z β A')) :
    Filtration2.CancelsOnSteps (d.Z β A) (d.Z β A') (d.Z β' N) := by
  refine (o.compatible_iff_inner_add_eq_zero _).2 ?_
  rw [d.b.trace_zero_on_real_span β' β N A ne.symm hN hA, d.b.trace_zero_on_real_span β' β N A' ne.symm hN hA', add_zero]

private theorem sheared_cancels_other_block {β β' : σ} (ne : β ≠ β') (w : ZMod (p ^ (j β + 1))) {N : Condition p (j β')} (hN : isTame N) :
    (d.shearedGrading β w).CancelsOnSteps (d.Z β' N) := by
  have o := (d.shearedGrading β w).of_equiv2
  rw [GradingRep.CancelsOnSteps, sheared_grading_up, shearedGrading_down] at *
  exact d.cancelsOnSteps_of_distinct_blocks ne (admissible_span_singleton _) (admissible_hyp 0) hN o

private theorem sheared_cancels_of_hyp_or_mem (β : σ) (w : ZMod (p ^ (j β + 1))) {N : Condition p (j β)} (hN : isTame N)
    (e : N ≤ hyp 1 0 ∨ basisVector 0 + w • basisVector 1 ∈ N) : (d.shearedGrading β w).CancelsOnSteps (d.Z β N) := by
  have additionLawsExistIff := (d.b.X β).additionLawsExistIff.toIsModularEmbedding
  have fg := Submodule.fg_span_singleton (R := ZMod (p ^ (j β + 1))) (basisVector 0 + w • basisVector 1 : LevelVector p (j β))
  rw [GradingRep.CancelsOnSteps, sheared_grading_up, shearedGrading_down]
  refine d.map_cancelsOnSteps (additionLawsExistIff.of_equiv2 (.inl fg) (admissible_hyp 0) (is_compl_span_add_smul_hyp w)) ?_
  rcases e with e | e
  · exact additionLawsExistIff.cancels_of_le_either fg (cofinite_hyp 1 0) (is_compl_span_add_smul_hyp w) hN (.inr e)
  · exact additionLawsExistIff.cancels_of_ge_either fg (cofinite_hyp 1 0) (is_compl_span_add_smul_hyp w) hN
      (.inl ((Submodule.span_singleton_le_iff_mem _ _).2 e))

private theorem basis_hyp_family_compatible : Filtration2.CompatibleOppositePairs (fun α : σ × Bool => d.Z α.1 (.span _ {basisVector α.2.toNat}))
    fun α => d.Z α.1 (hyp 1 α.2.toNat) := by
  have frame := fun β => (d.b.X β).additionLawsExistIff.toIsModularEmbedding.compatible_line_pairs 1
  have of_equiv2 := fun α : σ × Bool => FiniteRankModel.isoTransfer_equiv _ (d.b.size2 α.1 Unit) ((frame α.1).of_equiv2 α.2.toNat)
  refine ⟨of_equiv2, fun ⟨β, b⟩ ⟨β', b'⟩ => ?_⟩
  rcases eq_or_ne β β' with rfl | ne
  · exact ((frame β).eval_pairing_cancels b.toNat b'.toNat).imp (d.map_cancelsOnSteps ((frame β).of_equiv2 _)) (d.map_cancelsOnSteps ((frame β).of_equiv2 _))
  · exact ⟨d.cancelsOnSteps_of_distinct_blocks ne (admissible_span_singleton _) (admissible_hyp _) (admissible_span_singleton _) (of_equiv2 (β, b)),
      d.cancelsOnSteps_of_distinct_blocks ne (admissible_span_singleton _) (admissible_hyp _) (admissible_hyp _) (of_equiv2 (β, b))⟩

theorem exists_cellDecomposition : ∃ C, d.RoundedOppositePair C := by
  obtain ⟨C, coord, eval_pairing_cancels⟩ := d.basis_hyp_family_compatible.exists_cellDecomposition
  let π : (σ × Bool → ℝ) → logT σ := fun x β => (x (β, false), x (β, true))
  have measurable_coe_real : Measurable π := by fun_prop
  refine ⟨C.comap2 π measurable_coe_real, fun β a => ?_, fun β a => (coord (β, false) a).2, fun β a => ?_,
    fun β a => (coord (β, true) a).2, fun S hS E hE => eval_pairing_cancels S (fun ⟨β, b⟩ => ?_) _ (measurable_coe_real hE)⟩
  · exact d.sheared_grading_zero_up β ▸ (coord (β, false) a).1
  · exact d.secondGrading_up β ▸ (coord (β, true) a).1
  · have hSBeta := hS β
    rw [GradingRep.IsCellSplit, GradingRep.IsCellSplit, sheared_grading_zero_up, secondGrading_up] at hSBeta
    cases b
    exacts [hSBeta.1, hSBeta.2]
def C : MeasureLattice (logT σ) (W.M.Sub Unit) := d.exists_cellDecomposition.choose
theorem roundedOppositePair_C : d.RoundedOppositePair d.C := d.exists_cellDecomposition.choose_spec

include d in
theorem nondegenerate_shearFrame (z : σ → ℤ) : Uniform2 fun ω α => shearFrame z E α ω := by
  let shearMatrix : (σ → ℤ) → (σ × Bool → ZMod (p ^ n)) → σ × Bool → ZMod (p ^ n) := fun z x α =>
    if α.2 then x α else x α + z α.1 * x (α.1, true)
  have inv : ∀ z z' x, z + z' = 0 → shearMatrix z (shearMatrix z' x) = x := fun z z' x e => funext fun ⟨β, b⟩ => by
    have : (z β : ZMod (p ^ n)) + z' β = 0 := by rw [← Int.cast_add, ← Pi.add_apply, e, Pi.zero_apply, Int.cast_zero]
    cases b
    · simp only [shearMatrix, Bool.false_eq_true, ite_false, ite_true]
      linear_combination x (β, true) * this
    · simp [shearMatrix]
  let e : (σ × Bool → ZMod (p ^ n)) ≃ (σ × Bool → ZMod (p ^ n)) :=
    ⟨shearMatrix z, shearMatrix (-z), fun x => inv _ _ x (neg_add_cancel z), fun x => inv _ _ x (add_neg_cancel z)⟩
  convert d.exists_uniform_multiplier_of_lifts.comp (uniform_fibers_equiv e) using 1
  ext ω ⟨β, b⟩
  cases b <;> simp [shearFrame, e, shearMatrix]

private theorem shearedFiltration_single_weight (z : σ → ℤ) (β : σ) (b : Bool) {s t : σ → ℝ≥0}
    (e : ∀ α : σ × Bool, (if α.2 then t α.1 else s α.1) = if α = (β, b) then 1 else 0) :
    shearedFiltration ζ j E z s t = ζ (fun _ : Unit => shearFrame z E (β, b)) (Pi.single ((), ⟨j β, d.lt β⟩) 1) := by
  obtain ⟨_, _, zeta⟩ := d.ex.zeta
  let i : Unit ↪ σ × Bool := ⟨fun _ => (β, b), fun _ _ _ => rfl⟩
  rw [shearedFiltration_eq, zeta.sub _ i _ (d.nondegenerate_shearFrame z) fun q hq => ?_]
  · refine congrArg _ (funext fun ⟨⟨⟩, k⟩ => ?_)
    change pairedLevelWeights n j s t ((β, b), k) = _
    rw [pairedLevelWeights, e, ite_eq_left rfl]
    simp only [Pi.single_apply, Prod.mk.injEq, Fin.ext_iff, true_and]
  · have ne : q.1 ≠ (β, b) := fun h => hq ⟨(), h.symm⟩
    simp only [pairedLevelWeights, e, ite_eq_right ne, ite_self]

theorem shearedFiltration_single_left (z : σ → ℤ) (β : σ) : shearedFiltration ζ j E z (Pi.single β 1) 0 = (d.shearedGrading β (z β)).up := by
  have line := d.b.shiftValue β (z β) ⟨j β, d.lt β⟩ le_rfl
  rw [reduce_eq_castHom (d.lt β), map_intCast, linePoint_full] at line
  rw [d.shearedFiltration_single_weight z β false fun ⟨β', b⟩ => by cases b <;> simp [Pi.single_apply], sheared_grading_up]
  exact line.symm
theorem shearedFiltration_single_right (z : σ → ℤ) (β : σ) : shearedFiltration ζ j E z 0 (Pi.single β 1) = (d.secondGrading β).up := by
  rw [d.shearedFiltration_single_weight z β true fun ⟨β', b⟩ => by cases b <;> simp [Pi.single_apply]]
  exact (d.b.unitValue β ⟨j β, d.lt β⟩ le_rfl).symm
include d in
theorem shearedFiltration_add (z : σ → ℤ) (s t s' t' : σ → ℝ≥0) :
    shearedFiltration ζ j E z (s + s') (t + t') = shearedFiltration ζ j E z s t ⊞₂ shearedFiltration ζ j E z s' t' := by
  obtain ⟨_, _, zeta⟩ := d.ex.zeta
  rw [shearedFiltration_eq, shearedFiltration_eq, shearedFiltration_eq, ← zeta.add _ _ _ (d.nondegenerate_shearFrame z)]
  refine congrArg _ (funext fun q => ?_)
  simp only [pairedLevelWeights, Pi.add_apply]
  split_ifs <;> simp
include d in
private theorem shearedFiltration_smul (z : σ → ℤ) (c : ℝ≥0) (s t : σ → ℝ≥0) :
    shearedFiltration ζ j E z (c • s) (c • t) = c • shearedFiltration ζ j E z s t := by
  obtain ⟨_, _, zeta⟩ := d.ex.zeta
  rw [shearedFiltration_eq, shearedFiltration_eq, ← zeta.smul _ _ _ (d.nondegenerate_shearFrame z)]
  refine congrArg _ (funext fun q => ?_)
  simp only [pairedLevelWeights, Pi.smul_apply]
  split_ifs <;> simp

private theorem shearedFiltration_induction (z : σ → ℤ) {P : (σ → ℝ≥0) → (σ → ℝ≥0) → W.M.F → Prop} (zero : P 0 0 0)
    (add : ∀ s t y s' t' y', P s t y → P s' t' y' → P (s + s') (t + t') (y ⊞₂ y'))
    (left : ∀ β c, P (Pi.single β c) 0 (c • (d.shearedGrading β (z β)).up))
    (right : ∀ β c, P 0 (Pi.single β c) (c • (d.secondGrading β).up)) (s t : σ → ℝ≥0) : P s t (shearedFiltration ζ j E z s t) := by
  have origin : shearedFiltration ζ j E z 0 0 = 0 := by simpa using d.shearedFiltration_smul z 0 0 0
  have sum : ∀ s t s' t', P s t (shearedFiltration ζ j E z s t) → P s' t' (shearedFiltration ζ j E z s' t') →
      P (s + s') (t + t') (shearedFiltration ζ j E z (s + s') (t + t')) := fun s t s' t' h h' =>
    d.shearedFiltration_add z s t s' t' ▸ add _ _ _ _ _ _ h h'
  have left' : P s 0 (shearedFiltration ζ j E z s 0) := by
    induction s using Pi.single_induction with
    | zero => rwa [origin]
    | add s s' h h' => simpa only [add_zero] using sum _ _ _ _ h h'
    | single β c =>
      have := left β c
      rwa [← d.shearedFiltration_single_left z β, ← d.shearedFiltration_smul, _root_.smul_zero, ← Pi.single_smul, smul_eq_mul, mul_one] at this
  have right' : P 0 t (shearedFiltration ζ j E z 0 t) := by
    induction t using Pi.single_induction with
    | zero => rwa [origin]
    | add t t' h h' => simpa only [add_zero] using sum _ _ _ _ h h'
    | single β c =>
      have := right β c
      rwa [← d.shearedFiltration_single_right z β, ← d.shearedFiltration_smul, _root_.smul_zero, ← Pi.single_smul, smul_eq_mul, mul_one] at this
  simpa only [add_zero, zero_add] using sum _ _ _ _ left' right'

theorem cancelsOnSteps_of_adapted (β : σ) (w : ZMod (p ^ (j β + 1))) (z : σ → ℤ) {s t : σ → ℝ≥0} (hs : s β = 0) :
    (d.shearedGrading β w).CancelsOnSteps (shearedFiltration ζ j E z s t) := by
  have o := (d.shearedGrading β w).of_equiv2
  refine d.shearedFiltration_induction z (P := fun s _ y => s β = 0 → (d.shearedGrading β w).CancelsOnSteps y) (fun _ => o.compatible_const 0)
    (fun s _ _ s' _ _ h h' e => ?_) (fun β' c e => ?_) (fun β' c _ => o.compatible_smul ?_ c) s t hs
  · obtain ⟨e₁, e₂⟩ := add_eq_zero.1 e
    exact o.compatible_box (h e₁) (h' e₂)
  · rcases eq_or_ne β β' with rfl | ne
    · obtain rfl : c = 0 := by simpa using e
      rw [MetricCone.zero_smul2]
      exact o.compatible_const 0
    · exact o.compatible_smul (d.sheared_grading_up β' _ ▸ d.sheared_cancels_other_block ne w (admissible_span_singleton _)) c
  · rw [secondGrading_up]
    rcases eq_or_ne β β' with rfl | ne
    · exact d.sheared_cancels_of_hyp_or_mem β w (admissible_span_singleton _)
        (.inl ((Submodule.span_singleton_le_iff_mem _ _).2 (basisVector_mem_hyp_of_ne one_ne_zero)))
    · exact d.sheared_cancels_other_block ne w (admissible_span_singleton _)
theorem sheared_gradings_cancel_of_ne {β β' : σ} (h : β ≠ β') (w w') :
    (d.shearedGrading β w).CancelsOnSteps (d.shearedGrading β' w').up ∧ (d.shearedGrading β w).CancelsOnSteps (d.shearedGrading β' w').down2 :=
  ⟨d.sheared_grading_up β' w' ▸ d.sheared_cancels_other_block h w (admissible_span_singleton _), d.sheared_cancels_other_block h w (admissible_hyp 0)⟩

private theorem exists_lp_grading_coordinates : ∃ f g : σ → Lp ℝ 2 d.C.ν, ∀ β,
    ((f β =ᵐ[d.C.ν] fun ω => (ω β).1) ∧ d.C.level2 (f β) = (d.shearedGrading β 0).up ∧ d.C.level2 (-f β) = (d.shearedGrading β 0).down2) ∧
      (g β =ᵐ[d.C.ν] fun ω => (ω β).2) ∧ d.C.level2 (g β) = (d.secondGrading β).up ∧ d.C.level2 (-g β) = (d.secondGrading β).down2 := by
  choose f hf using fun β => MeasureFiltrations.exists_lp_of_opposite_level_sets d.C (g := fun ω => (ω β).1) (by fun_prop)
    fun a => ⟨d.roundedOppositePair_C.cell_up_fst β a, d.roundedOppositePair_C.cell_down_fst β a⟩
  choose g hg using fun β => MeasureFiltrations.exists_lp_of_opposite_level_sets d.C (g := fun ω => (ω β).2) (by fun_prop)
    fun a => ⟨d.roundedOppositePair_C.cell_up_snd β a, d.roundedOppositePair_C.cellStep β a⟩
  exact ⟨f, g, fun β => ⟨hf β, hg β⟩⟩

private theorem coord_sum_cells (β : σ) (a : ℝ) :
    d.C.cell {ω | a ≤ lowerUnit ω β} = (d.Z β (.span _ {basisVector 0} ⊔ .span _ {basisVector 1})).step a ∧
      d.C.cell {ω | a ≤ -lowerUnit ω β} = (d.Z β (hyp 1 0 ⊓ hyp 1 1)).step a := by
  obtain ⟨f, g, h⟩ := d.exists_lp_grading_coordinates
  obtain ⟨⟨hInnerLeft, hInnerMid, fd⟩, eg, hOuterMid, hOuterRight⟩ := h β
  have additionLawsExistIff := (d.b.X β).additionLawsExistIff.toIsModularEmbedding
  have measurable_coe_real : Measurable fun ω : logT σ => lowerUnit ω β := (measurable_pi_apply β).comp measurable_coordSum
  have e : ⇑(f β + g β) =ᵐ[d.C.ν] fun ω => lowerUnit ω β := (Lp.coeFn_add _ _).trans (hInnerLeft.add eg)
  have le : (.span _ {basisVector 1} : Condition p (j β)) ≤ hyp 1 0 :=
    (Submodule.span_singleton_le_iff_mem _ _).2 (basisVector_mem_hyp_of_ne one_ne_zero)
  have le' : (.span _ {basisVector 0} : Condition p (j β)) ≤ hyp 1 1 :=
    (Submodule.span_singleton_le_iff_mem _ _).2 (basisVector_mem_hyp_of_ne zero_ne_one)
  constructor
  · rw [← d.C.filtration_step _ measurable_coe_real e, d.C.filtration_add, hInnerMid, hOuterMid, sheared_grading_zero_up, secondGrading_up, ← FiniteRankModel.isoTransfer_add,
      additionLawsExistIff.zeta_sup_of_disjoint (admissible_span_singleton (basisVector 0)) (admissible_span_singleton _) ((isCompl_span_hyp 1 0).disjoint.mono_right le)]
  · rw [← d.C.filtration_step _ measurable_coe_real.fun_neg ((Lp.coeFn_neg _).trans e.neg), neg_add, d.C.filtration_add, fd, hOuterRight, shearedGrading_down, secondGrading_down,
      ← FiniteRankModel.isoTransfer_add, additionLawsExistIff.zeta_inf_of_codisjoint (admissible_hyp 0) (admissible_hyp 1)
        ((isCompl_span_hyp 1 0).codisjoint.symm.mono_right le')]

theorem sheared_split_coord_sum_cell (β : σ) (w : ZMod (p ^ (j β + 1))) {F : Set (σ → ℝ)} (hF : MeasurableSet F) :
    (d.shearedGrading β w).IsCellSplit (d.C.cell (lowerUnit ⁻¹' F)) := by
  have hPairTameAtEverySlot : ∀ β', isTame (.span _ {basisVector 0} ⊔ .span _ {basisVector 1} : Condition p (j β')) := fun _ => (admissible_span_singleton _).sup2 (admissible_span_singleton _)
  have hHypInf : ∀ β', isTame (hyp 1 0 ⊓ hyp 1 1 : Condition p (j β')) := fun _ => (admissible_hyp 0).inf2 (admissible_hyp 1)
  refine (d.shearedGrading β w).of_equiv2.isCellSplit_family.cell_preimage_mem d.C measurable_coordSum (fun β' a => ?_) (fun β' a => ?_) hF
  · rw [(d.coord_sum_cells β' a).1]
    rcases eq_or_ne β β' with rfl | ne
    · exact d.sheared_cancels_of_hyp_or_mem β w (hPairTameAtEverySlot β) (.inr (Submodule.add_mem_sup (Submodule.mem_span_singleton_self _)
        (Submodule.smul_mem _ w (Submodule.mem_span_singleton_self _)))) a
    · exact d.sheared_cancels_other_block ne w (hPairTameAtEverySlot β') a
  · rw [(d.coord_sum_cells β' a).2]
    rcases eq_or_ne β β' with rfl | ne
    · exact d.sheared_cancels_of_hyp_or_mem β w (hHypInf β) (.inl inf_le_left) a
    · exact d.sheared_cancels_other_block ne w (hHypInf β') a
theorem zero_shear_step_eq_cell (s t : σ → ℝ≥0) (c : ℝ) : (shearedFiltration ζ j E 0 s t).step c = d.C.cell {ω | c ≤ ratio_scalar_descends s t ω} := by
  obtain ⟨f, g, h⟩ := d.exists_lp_grading_coordinates
  have level : ∃ u : Lp ℝ 2 d.C.ν, u =ᵐ[d.C.ν] ratio_scalar_descends s t ∧ d.C.level2 u = shearedFiltration ζ j E 0 s t := by
    refine d.shearedFiltration_induction 0 (P := fun s t y => ∃ u : Lp ℝ 2 d.C.ν, u =ᵐ[d.C.ν] ratio_scalar_descends s t ∧ d.C.level2 u = y)
      ⟨0, (Lp.coeFn_zero ..).trans (.of_forall fun ω => by simp [ratio_scalar_descends]), d.C.filtration_zero⟩ ?_ (fun β c => ?_)
      (fun β c => ?_) s t
    · rintro s t _ s' t' _ ⟨u, hEq19, rfl⟩ ⟨u', huRel, rfl⟩
      refine ⟨u + u', ((Lp.coeFn_add _ _).trans (hEq19.add huRel)).trans (.of_forall fun ω => ?_), d.C.filtration_add u u'⟩
      simp only [ratio_scalar_descends, Pi.add_apply, NNReal.coe_add, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun β _ => by ring
    · refine ⟨(c : ℝ) • f β, ?_, by rw [d.C.filtration_smul, (h β).1.2.1, Pi.zero_apply, Int.cast_zero]⟩
      filter_upwards [Lp.coeFn_smul (c : ℝ) (f β), (h β).1.1] with ω e e'
      simp [e, e', ratio_scalar_descends, Pi.single_apply, apply_ite NNReal.toReal]
    · refine ⟨(c : ℝ) • g β, ?_, by rw [d.C.filtration_smul, (h β).2.2.1]⟩
      filter_upwards [Lp.coeFn_smul (c : ℝ) (g β), (h β).2.1] with ω e e'
      simp [e, e', ratio_scalar_descends, Pi.single_apply, apply_ite NNReal.toReal]
  obtain ⟨u, hEq19, hu⟩ := level
  rw [← hu, d.C.filtration_step u (measurable_weightedSum s t) hEq19]

include d in
private theorem shearedFiltration_add_single (z : σ → ℤ) (β : σ) (c : ℤ) {s t : σ → ℝ≥0} (h : s β ≤ t β) :
    shearedFiltration ζ j E (z + Pi.single β c) s t = shearedFiltration ζ j E z s t := by
  obtain ⟨_, _, zeta⟩ := d.ex.zeta
  rw [shearedFiltration_eq, shearedFiltration_eq, ← zeta.shearMatrix (shearFrame z E) _ (β, false) (β, true) 1 c (by simp) isUnit_one (d.nondegenerate_shearFrame z) fun m => ?_]
  · refine congrArg (ζ · _) (funext fun ⟨β', b⟩ => funext fun ω => ?_)
    cases b
    · rcases eq_or_ne β' β with rfl | ne
      · simp [shearFrame, add_mul, add_assoc]
      · simp [shearFrame, ne]
    · simp [shearFrame]
  · refine Finset.sum_le_sum fun i _ => ?_
    simp only [pairedLevelWeights, Bool.false_eq_true, ite_false, ite_true]
    split_ifs
    exacts [h, le_rfl, le_rfl]
include d in
theorem perm_apply_eq_of_fixes_torsion (z : σ → ℤ) {s t : σ → ℝ≥0} (h : s ≤ t) : shearedFiltration ζ j E z s t = shearedFiltration ζ j E 0 s t := by
  have shift : ∀ z', shearedFiltration ζ j E (z' + z) s t = shearedFiltration ζ j E z' s t := by
    induction z using Pi.single_induction with
    | zero => simp
    | add z₁ z₂ h₁ h₂ => exact fun z' => by rw [← add_assoc, h₂, h₁]
    | single β c => exact fun z' => d.shearedFiltration_add_single z' β c (h β)
  simpa using shift 0
include d in
theorem move (z : σ → ℤ) : ∃ g : W.M.Sub Unit ≃o W.M.Sub Unit, (∀ S, size2 (g S) = size2 S) ∧
    ∀ s t c, g ((shearedFiltration ζ j E 0 s t).step c) = (shearedFiltration ζ j E z s t).step c := by
  obtain ⟨_, _, zeta⟩ := d.ex.zeta
  obtain ⟨g, hg⟩ := conj' (d.nondegenerate_shearFrame 0).1 (d.nondegenerate_shearFrame z).1 (Locality.same_law_of_nondegenerate (d.nondegenerate_shearFrame 0) (d.nondegenerate_shearFrame z))
  have frame : (fun α => rename2 g (shearFrame 0 E α)) = shearFrame z E := funext fun α => funext fun ω => congrFun (congrFun hg ω) α
  refine ⟨(groupAut ⟨W.act, W.hActDim⟩ g).1, W.hActDim g Unit, fun s t c => ?_⟩
  rw [shearedFiltration_eq, shearedFiltration_eq, ← frame, ← zeta.hEquivariant _ _ g (d.nondegenerate_shearFrame 0)]
  rfl
end GaussianFiltrationData

end AuxiliaryTheory.CoordinateModels.AuxiliaryEstimate
