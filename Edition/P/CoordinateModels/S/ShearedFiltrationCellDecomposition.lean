/- Reading edition
Defines sheared coordinates and filtrations from a prime power combination, proves
opposition and cancellation relations for graded pieces, constructs a rounded opposite
pair cell decomposition, and shows shear invariance when s ≤ t.
-/

module

public import P.CoordinateModels.G.GaussianStripMeasurabilityAndScaling
public import P.CoordinateModels.A.AffineLineGradingsAndWittCoefficientBoundsPart2
import P.CoordinateModels.T.TameSubmoduleFiltrationLawsPart2
import P.Auxiliary.C.CellMeasurableSpaceConstruction
import P.Auxiliary.L.LevelSetSquareIntegrability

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
def shearedFiltration (ζ : EffectiveMixedShimuraModelForm.PrimePowerCombination W n) (j : σ → ℕ) (E : σ × Bool → SampleDomain → ZMod (p ^ n)) (z : σ → ℤ)
    (s t : σ → ℝ≥0) : W.M.F :=
  ζ (shearFrame z E) (pairedLevelWeights n j s t)
private theorem shearedFiltration_eq (z : σ → ℤ) (s t : σ → ℝ≥0) :
    shearedFiltration ζ j E z s t = ζ (shearFrame z E) (pairedLevelWeights n j s t) := rfl
structure GaussianFiltrationData (ζ : EffectiveMixedShimuraModelForm.PrimePowerCombination W n) (κ : ℝ) (j : σ → ℕ) (E : σ × Bool → SampleDomain → ZMod (p ^ n)) where
  ex : IsAdmissibleZeta ζ κ
  lt : ∀ β, j β < n
  exists_uniform_multiplier_of_lifts : Uniform2 fun ω α => E α ω
  b : BlockData ζ κ j E

theorem second_line_hyp_opposite {m : ℕ} {Ω : FiniteRankModel.{0} (PrimeFieldClosure p)} (X : TorusOrbits m Ω κ) :
    Filtration2.IsOpposite (X.ζ (linearCombo (basisVector 1) (m + 1))) (X.ζ (hyp 1 1)) := by
  rw [linePoint_full]
  exact (X.additionLawsExistIff.toIsModularEmbedding.span_hyp_filtration_relation 1).of_equiv2 1
section ShearComplementarity
variable {m : ℕ}
private theorem admissible_span_singleton (v : LevelVector p m) : isTame (.span _ {v} : Condition p m) :=
  .inl (Submodule.fg_span_singleton _)
private theorem admissible_hyp (l : ℕ) : isTame (hyp 1 l : Condition p m) := .inr (cofinite_hyp 1 l)
private theorem basisVector_mem_hyp_of_ne {l l' : ℕ} (ne : l ≠ l') : basisVector l ∈ (hyp 1 l' : Condition p m) :=
  Submodule.subset_span ⟨l, ne, rfl⟩
private theorem is_compl_span_add_smul_hyp (w : ZMod (p ^ (m + 1))) :
    IsCompl (.span _ {basisVector 0 + w • basisVector 1} : Condition p m) (hyp 1 0) := by
  have c : IsCompl (.span _ {basisVector 0} : Condition p m) (hyp 1 0) := isCompl_span_hyp 1 0
  have h1 : w • basisVector 1 ∈ (hyp 1 0 : Condition p m) := Submodule.smul_mem _ w (basisVector_mem_hyp_of_ne one_ne_zero)
  refine ⟨Submodule.disjoint_def.2 fun _ hvMem hv' => ?_, codisjoint_iff.2 (top_unique ?_)⟩
  · obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hvMem
    have := c.disjoint.le_bot ⟨Submodule.smul_mem _ a (Submodule.mem_span_singleton_self _),
      by simpa using Submodule.sub_mem _ hv' (Submodule.smul_mem _ a h1)⟩
    simp at this; simp [this]
  · rw [← c.sup_eq_top]
    refine sup_le ((Submodule.span_singleton_le_iff_mem _ _).2 ?_) le_sup_right
    have := Submodule.sub_mem _
      (Submodule.mem_sup_left (Submodule.mem_span_singleton_self (basisVector 0 + w • basisVector 1)))
      (Submodule.mem_sup_right (S := (.span _ {basisVector 0 + w • basisVector 1} : Condition p m)) h1)
    simpa using this
end ShearComplementarity

namespace GaussianFiltrationData
variable (d : GaussianFiltrationData ζ κ j E)
def shearedGrading (β : σ) (z : ZMod (p ^ (j β + 1))) : GradingRep W.M := ((d.b.X β).slopeGrading z).map (d.b.size2 β)
def secondGrading (β : σ) : GradingRep W.M := GradingRep.map (d.b.size2 β) ⟨_, _, second_line_hyp_opposite (d.b.X β)⟩
structure RoundedOppositePair (C : MeasureLattice (logT σ) (W.M.Sub Unit)) : Prop where
  cell_up_fst : ∀ β a, C.cell {ω | a ≤ (ω β).1} = (d.shearedGrading β 0).up.step a
  cell_down_fst : ∀ β a, C.cell {ω | a ≤ -(ω β).1} = (d.shearedGrading β 0).down2.step a
  cell_up_snd : ∀ β a, C.cell {ω | a ≤ (ω β).2} = (d.secondGrading β).up.step a
  cellStepEq : ∀ β a, C.cell {ω | a ≤ -(ω β).2} = (d.secondGrading β).down2.step a
  eval_pairing_cancels : ∀ S, (∀ β, (d.shearedGrading β 0).IsCellSplit S ∧ (d.secondGrading β).IsCellSplit S) → C.IsCellSplit S

private abbrev Z (β : σ) (N : Condition p (j β)) : W.M.F := mapFilt (d.b.size2 β) ((d.b.X β).ζ N)

private theorem sheared_grading_up (β : σ) (w : ZMod (p ^ (j β + 1))) :
    (d.shearedGrading β w).up = d.Z β (.span _ {basisVector 0 + w • basisVector 1}) := by
  change mapFilt (d.b.size2 β) ((d.b.X β).slopeGrading w).up = _
  rw [TorusOrbits.slope_grading_up, linePoint_full]
private theorem sheared_grading_zero_up (β : σ) : (d.shearedGrading β 0).up = d.Z β (.span _ {basisVector 0}) := by
  simp [sheared_grading_up]
private theorem shearedGrading_down (β : σ) (w : ZMod (p ^ (j β + 1))) : (d.shearedGrading β w).down2 = d.Z β (hyp 1 0) := rfl
private theorem secondGrading_up (β : σ) : (d.secondGrading β).up = d.Z β (.span _ {basisVector 1}) := by
  change mapFilt (d.b.size2 β) ((d.b.X β).ζ (linearCombo (basisVector 1) (j β + 1))) = _
  rw [linePoint_full]
private theorem secondGrading_down (β : σ) : (d.secondGrading β).down2 = d.Z β (hyp 1 1) := rfl
private theorem map_cancelsOnSteps {β : σ} {A A' N : Condition p (j β)} (o : Filtration2.IsOpposite ((d.b.X β).ζ A) ((d.b.X β).ζ A'))
    (h : Filtration2.CancelsOnSteps ((d.b.X β).ζ A) ((d.b.X β).ζ A') ((d.b.X β).ζ N)) :
    Filtration2.CancelsOnSteps (d.Z β A) (d.Z β A') (d.Z β N) := by
  refine ((FiniteRankModel.isoTransfer_equiv _ _ o).compatible_iff_inner_add_eq_zero _).2 ?_
  rw [FiniteRankModel.inner_isoTransfer, FiniteRankModel.inner_isoTransfer]
  exact (o.compatible_iff_inner_add_eq_zero _).1 h
private theorem cancelsOnSteps_of_distinct_blocks {β β' : σ} (ne : β ≠ β') {A A' : Condition p (j β)} {N : Condition p (j β')}
    (hA : isTame A) (hA' : isTame A') (hN : isTame N) (o : Filtration2.IsOpposite (d.Z β A) (d.Z β A')) :
    Filtration2.CancelsOnSteps (d.Z β A) (d.Z β A') (d.Z β' N) := by
  refine (o.compatible_iff_inner_add_eq_zero _).2 ?_
  rw [inner_comm, d.b.trace_zero_on_real_span β β' A N ne hA hN, inner_comm, d.b.trace_zero_on_real_span β β' A' N ne hA' hN, add_zero]
private theorem sheared_cancels_other_block {β β' : σ} (ne : β ≠ β') (w : ZMod (p ^ (j β + 1)))
    {N : Condition p (j β')} (hN : isTame N) :
    (d.shearedGrading β w).CancelsOnSteps (d.Z β' N) := by
  exact d.cancelsOnSteps_of_distinct_blocks ne (admissible_span_singleton _) (admissible_hyp 0) hN (d.shearedGrading β w).of_equiv2
private theorem sheared_cancels_of_hyp_or_mem (β : σ) (w : ZMod (p ^ (j β + 1))) {N : Condition p (j β)} (hN : isTame N)
    (e : N ≤ hyp 1 0 ∨ basisVector 0 + w • basisVector 1 ∈ N) : (d.shearedGrading β w).CancelsOnSteps (d.Z β N) := by
  have c := is_compl_span_add_smul_hyp w
  have hTowerAux := (d.b.X β).additionLawsExistIff.toIsModularEmbedding
  change Filtration2.CancelsOnSteps (d.shearedGrading β w).up (d.shearedGrading β w).down2 _
  rw [sheared_grading_up, shearedGrading_down]
  refine d.map_cancelsOnSteps (hTowerAux.of_equiv2 (admissible_span_singleton _) (admissible_hyp 0) c) ?_
  exact e.elim (fun e => hTowerAux.cancels_of_le_either (Submodule.fg_span_singleton _) (cofinite_hyp 1 0) c hN (.inr e))
    fun e => hTowerAux.cancels_of_ge_either (Submodule.fg_span_singleton _) (cofinite_hyp 1 0) c hN
      (.inl ((Submodule.span_singleton_le_iff_mem _ _).2 e))
private theorem basis_hyp_family_compatible : Filtration2.CompatibleOppositePairs (fun α : σ × Bool => d.Z α.1 (.span _ {basisVector α.2.toNat}))
    fun α => d.Z α.1 (hyp 1 α.2.toNat) := by
  refine ⟨fun α => FiniteRankModel.isoTransfer_equiv _ _ (((d.b.X α.1).additionLawsExistIff.toIsModularEmbedding.span_hyp_filtration_relation 1).of_equiv2 _),
    fun ⟨β, b⟩ ⟨β', b'⟩ => ?_⟩
  have k := (d.b.X β).additionLawsExistIff.toIsModularEmbedding.span_hyp_filtration_relation 1
  rcases eq_or_ne β β' with rfl | ne
  · exact ⟨d.map_cancelsOnSteps (k.of_equiv2 b.toNat) (k.eval_pairing_cancels _ b'.toNat).1,
      d.map_cancelsOnSteps (k.of_equiv2 b.toNat) (k.eval_pairing_cancels _ b'.toNat).2⟩
  · have o := FiniteRankModel.isoTransfer_equiv (d.b.φ β) (d.b.size2 β Unit) (k.of_equiv2 b.toNat)
    exact ⟨d.cancelsOnSteps_of_distinct_blocks ne (admissible_span_singleton _) (admissible_hyp _) (admissible_span_singleton _) o,
      d.cancelsOnSteps_of_distinct_blocks ne (admissible_span_singleton _) (admissible_hyp _) (admissible_hyp _) o⟩
theorem exists_cellDecomposition : ∃ C, d.RoundedOppositePair C := by
  obtain ⟨C₀, coord, eval_pairing_cancels⟩ := d.basis_hyp_family_compatible.exists_cellDecomposition
  let π : (σ × Bool → ℝ) → logT σ := fun q β => (q (β, false), q (β, true))
  have hπ : Measurable π := measurable_pi_iff.2 fun β => by fun_prop
  refine ⟨C₀.comap2 π hπ, fun β a => ?_, fun β a => (coord (β, false) a).2, fun β a => ?_,
    fun β a => (coord (β, true) a).2, fun S hS E hE => eval_pairing_cancels S (fun ⟨β, b⟩ => ?_) _ (hπ hE)⟩
  · rw [sheared_grading_zero_up]; exact (coord (β, false) a).1
  · rw [secondGrading_up]; exact (coord (β, true) a).1
  · cases b
    exacts [by simpa [GradingRep.IsCellSplit, sheared_grading_zero_up, shearedGrading_down] using (hS β).1,
      by simpa [GradingRep.IsCellSplit, secondGrading_up, secondGrading_down] using (hS β).2]
def C : MeasureLattice (logT σ) (W.M.Sub Unit) := d.exists_cellDecomposition.choose
theorem roundedOppositePair_C : d.RoundedOppositePair d.C := d.exists_cellDecomposition.choose_spec
include d in
theorem nondegenerate_shearFrame (z : σ → ℤ) : Uniform2 fun ω α => shearFrame z E α ω := by
  let e : (σ × Bool → ZMod (p ^ n)) ≃ _ :=
    { toFun := fun v α => if α.2 then v α else v α + z α.1 * v (α.1, true)
      invFun := fun v α => if α.2 then v α else v α - z α.1 * v (α.1, true)
      left_inv := fun v => funext fun ⟨β, b⟩ => by cases b <;> simp
      right_inv := fun v => funext fun ⟨β, b⟩ => by cases b <;> simp }
  have h : (fun ω α => shearFrame z E α ω) = fun ω => e (fun α => E α ω) := by
    funext ω ⟨β, b⟩; cases b <;> simp [e, shearFrame]
  rw [h]
  exact ⟨d.exists_uniform_multiplier_of_lifts.1.imp fun _ hI _ _ h => congrArg e (hI h), fun c => by
    simp only [Equiv.apply_eq_iff_eq_symm_apply]; exact d.exists_uniform_multiplier_of_lifts.2 _⟩
private theorem shearedFiltration_single_weight (z : σ → ℤ) (β : σ) (b : Bool) {s t : σ → ℝ≥0}
    (e : ∀ α : σ × Bool, (if α.2 then t α.1 else s α.1) = if α = (β, b) then 1 else 0) :
    shearedFiltration ζ j E z s t = ζ (fun _ : Unit => shearFrame z E (β, b)) (Pi.single ((), ⟨j β, d.lt β⟩) 1) := by
  obtain ⟨_, _, hz⟩ := d.ex.zeta
  have hw : pairedLevelWeights n j s t = Pi.single ((β, b), (⟨j β, d.lt β⟩ : Fin n)) 1 := by
    funext ⟨α, i⟩; simp only [pairedLevelWeights, e]
    by_cases h : α = (β, b) <;> simp [Pi.single_apply, h, Fin.ext_iff]
  rw [shearedFiltration_eq, hw]
  refine (hz.sub (shearFrame z E) ⟨fun _ : Unit => (β, b), fun _ _ _ => rfl⟩ _ (d.nondegenerate_shearFrame z)
    fun q hq => ?_).trans ?_
  · rw [Pi.single_apply, if_neg]; rintro rfl; exact hq ⟨(), rfl⟩
  · congr 1; funext ⟨⟨⟩, i⟩; simp [Pi.single_apply]; exact if_congr (and_iff_right rfl) rfl rfl
theorem shearedFiltration_single_left (z : σ → ℤ) (β : σ) : shearedFiltration ζ j E z (Pi.single β 1) 0 = (d.shearedGrading β (z β)).up := by
  have hr : reduce2 p (j β + 1) ((z β : ℤ) : ZMod (p ^ n)) = ((z β : ℤ) : ZMod (p ^ (j β + 1))) := by
    rw [reduce_eq_castHom (d.lt β), map_intCast]
  rw [d.shearedFiltration_single_weight z β false (s := Pi.single β 1) (t := 0) fun ⟨β', c⟩ => by
    cases c <;> simp [Pi.single_apply], sheared_grading_up, ← linePoint_full, ← hr]
  exact (d.b.shiftValue β _ ⟨j β, d.lt β⟩ le_rfl).symm
theorem shearedFiltration_single_right (z : σ → ℤ) (β : σ) : shearedFiltration ζ j E z 0 (Pi.single β 1) = (d.secondGrading β).up := by
  rw [d.shearedFiltration_single_weight z β true (s := 0) (t := Pi.single β 1) fun ⟨β', c⟩ => by
    cases c <;> simp [Pi.single_apply]]
  exact (d.b.unitValue β ⟨j β, d.lt β⟩ le_rfl).symm
include d in
theorem shearedFiltration_add (z : σ → ℤ) (s t s' t' : σ → ℝ≥0) :
    shearedFiltration ζ j E z (s + s') (t + t') = shearedFiltration ζ j E z s t ⊞₂ shearedFiltration ζ j E z s' t' := by
  obtain ⟨_, _, hz⟩ := d.ex.zeta
  simp only [shearedFiltration_eq]
  rw [← hz.add _ _ _ (d.nondegenerate_shearFrame z)]
  congr 1
  funext q
  simp only [pairedLevelWeights, Pi.add_apply]
  split_ifs <;> simp
include d in
private theorem shearedFiltration_smul (z : σ → ℤ) (c : ℝ≥0) (s t : σ → ℝ≥0) :
    shearedFiltration ζ j E z (c • s) (c • t) = c • shearedFiltration ζ j E z s t := by
  obtain ⟨_, _, hz⟩ := d.ex.zeta
  simp only [shearedFiltration_eq]
  rw [← hz.smul _ _ _ (d.nondegenerate_shearFrame z)]
  congr 1
  funext q
  simp only [pairedLevelWeights, Pi.smul_apply]
  split_ifs <;> simp
private theorem shearedFiltration_induction (z : σ → ℤ) {P : (σ → ℝ≥0) → (σ → ℝ≥0) → W.M.F → Prop} (zero : P 0 0 0)
    (add : ∀ s t y s' t' y', P s t y → P s' t' y' → P (s + s') (t + t') (y ⊞₂ y'))
    (left : ∀ β c, P (Pi.single β c) 0 (c • (d.shearedGrading β (z β)).up))
    (right : ∀ β c, P 0 (Pi.single β c) (c • (d.secondGrading β).up)) (s t : σ → ℝ≥0) :
    P s t (shearedFiltration ζ j E z s t) := by
  have h0 : shearedFiltration ζ j E z 0 0 = 0 := by simpa using d.shearedFiltration_smul z 0 0 0
  have k := Finset.sum_induction (s := Finset.univ)
    (fun β => (Pi.single β (s β), Pi.single β (t β)))
    (fun q => P q.1 q.2 (shearedFiltration ζ j E z q.1 q.2))
    (fun a b ha hb => by simpa [d.shearedFiltration_add] using add _ _ _ _ _ _ ha hb) (by simpa [h0] using zero)
    fun β _ => by
      simpa [← Pi.single_smul', ← d.shearedFiltration_smul, ← d.shearedFiltration_add, ← d.shearedFiltration_single_left z β, ← d.shearedFiltration_single_right z β]
        using add _ _ _ _ _ _ (left β (s β)) (right β (t β))
  simpa [Prod.fst_sum, Prod.snd_sum, Finset.univ_sum_single] using k
theorem cancelsOnSteps_of_adapted (β : σ) (w : ZMod (p ^ (j β + 1))) (z : σ → ℤ) {s t : σ → ℝ≥0} (hs : s β = 0) :
    (d.shearedGrading β w).CancelsOnSteps (shearedFiltration ζ j E z s t) := by
  have o := (d.shearedGrading β w).of_equiv2
  refine (o.compatible_iff_inner_add_eq_zero _).2 (d.shearedFiltration_induction z
    (P := fun s t y => s β = 0 → MetricCone.Orthogonal2 (d.shearedGrading β w).up (d.shearedGrading β w).down2 y)
    (fun _ => compatible_zero _ _) (fun s t y s' t' y' h h' e => ?_) (fun β' c e => ?_)
    (fun β' c _ => .smul ?_ c) s t hs)
  · have e' : s β + s' β = 0 := e
    exact MetricCone.Orthogonal2.box o (h (add_eq_zero.1 e').1) (h' (add_eq_zero.1 e').2)
  · rcases eq_or_ne β β' with rfl | ne
    · simp only [Pi.single_eq_same] at e; subst e; simpa using compatible_zero _ _
    · exact .smul ((o.compatible_iff_inner_add_eq_zero _).1 (d.sheared_cancels_other_block ne w (admissible_span_singleton _))) c
  · refine (o.compatible_iff_inner_add_eq_zero _).1 ?_
    rw [secondGrading_up]
    rcases eq_or_ne β β' with rfl | ne
    · exact d.sheared_cancels_of_hyp_or_mem β w (admissible_span_singleton _)
        (.inl ((Submodule.span_singleton_le_iff_mem _ _).2 (basisVector_mem_hyp_of_ne one_ne_zero)))
    · exact d.sheared_cancels_other_block ne w (admissible_span_singleton _)
theorem sheared_gradings_cancel_of_ne {β β' : σ} (h : β ≠ β') (w w') :
    (d.shearedGrading β w).CancelsOnSteps (d.shearedGrading β' w').up ∧ (d.shearedGrading β w).CancelsOnSteps (d.shearedGrading β' w').down2 := by
  rw [sheared_grading_up, shearedGrading_down]
  exact ⟨d.sheared_cancels_other_block h w (admissible_span_singleton _), d.sheared_cancels_other_block h w (admissible_hyp 0)⟩
private theorem exists_lp_grading_coordinates : ∃ f g : σ → Lp ℝ 2 d.C.ν, ∀ β,
    ((f β =ᵐ[d.C.ν] fun ω => (ω β).1) ∧ d.C.level2 (f β) = (d.shearedGrading β 0).up ∧
      d.C.level2 (-f β) = (d.shearedGrading β 0).down2) ∧
      (g β =ᵐ[d.C.ν] fun ω => (ω β).2) ∧ d.C.level2 (g β) = (d.secondGrading β).up ∧
      d.C.level2 (-g β) = (d.secondGrading β).down2 := by
  have c := d.roundedOppositePair_C
  choose f hf using fun β => MeasureFiltrations.exists_lp_of_opposite_level_sets d.C
    ((measurable_pi_apply β).fst) fun a => ⟨c.cell_up_fst β a, c.cell_down_fst β a⟩
  choose g hg using fun β => MeasureFiltrations.exists_lp_of_opposite_level_sets d.C
    ((measurable_pi_apply β).snd) fun a => ⟨c.cell_up_snd β a, c.cellStepEq β a⟩
  exact ⟨f, g, fun β => ⟨hf β, hg β⟩⟩
private theorem coord_sum_cells (β : σ) (a : ℝ) :
    d.C.cell {ω | a ≤ lowerUnit ω β} = (d.Z β (.span _ {basisVector 0} ⊔ .span _ {basisVector 1})).step a ∧
      d.C.cell {ω | a ≤ -lowerUnit ω β} = (d.Z β (hyp 1 0 ⊓ hyp 1 1)).step a := by
  obtain ⟨f, g, h⟩ := d.exists_lp_grading_coordinates
  obtain ⟨⟨hf, f1, f2⟩, hg, g1, g2⟩ := h β
  have hDisjointSpans : Disjoint (.span _ {basisVector 0} : Condition p (j β)) (.span _ {basisVector 1}) :=
    (isCompl_span_hyp 1 1).disjoint.symm.mono_left
      ((Submodule.span_singleton_le_iff_mem _ _).2 (basisVector_mem_hyp_of_ne zero_ne_one))
  have e := (Lp.coeFn_add (f β) (g β)).trans (hf.add hg)
  have m : Measurable fun ω : logT σ => lowerUnit ω β := (measurable_pi_apply β).comp measurable_coordSum
  refine ⟨(d.C.step_level_relation _ m e a).symm.trans ?_,
    (d.C.step_level_relation _ m.neg ((Lp.coeFn_neg _).trans e.neg) a).symm.trans ?_⟩
  · rw [d.C.filtration_add, f1, g1, sheared_grading_zero_up, secondGrading_up, ← FiniteRankModel.isoTransfer_add,
      (d.b.X β).additionLawsExistIff.zeta_sup_of_disjoint (admissible_span_singleton _) (admissible_span_singleton _) hDisjointSpans]
  · rw [neg_add, d.C.filtration_add, f2, g2, shearedGrading_down, secondGrading_down, ← FiniteRankModel.isoTransfer_add,
      (d.b.X β).additionLawsExistIff.zeta_inf_of_codisjoint (admissible_hyp 0) (admissible_hyp 1)
        ((isCompl_span_hyp 1 1).codisjoint.mono_left
          ((Submodule.span_singleton_le_iff_mem _ _).2 (basisVector_mem_hyp_of_ne one_ne_zero)))]
theorem sheared_split_coord_sum_cell (β : σ) (w : ZMod (p ^ (j β + 1))) {F : Set (σ → ℝ)} (hF : MeasurableSet F) :
    (d.shearedGrading β w).IsCellSplit (d.C.cell (lowerUnit ⁻¹' F)) := by
  refine (d.shearedGrading β w).of_equiv2.isCellSplit_family.cell_preimage_mem d.C measurable_coordSum (fun β' a => ?_)
    (fun β' a => ?_) hF <;> simp only [d.coord_sum_cells] <;> rcases eq_or_ne β β' with rfl | ne
  exacts [d.sheared_cancels_of_hyp_or_mem β w ((admissible_span_singleton _).sup2 (admissible_span_singleton _)) (.inr
      (add_mem (Submodule.mem_sup_left (Submodule.mem_span_singleton_self _))
      (Submodule.mem_sup_right (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _))))) a,
    d.sheared_cancels_other_block ne w ((admissible_span_singleton _).sup2 (admissible_span_singleton _)) a,
    d.sheared_cancels_of_hyp_or_mem β w ((admissible_hyp 0).inf2 (admissible_hyp 1)) (.inl inf_le_left) a,
    d.sheared_cancels_other_block ne w ((admissible_hyp 0).inf2 (admissible_hyp 1)) a]
theorem zero_shear_step_eq_cell (s t : σ → ℝ≥0) (c : ℝ) :
    (shearedFiltration ζ j E 0 s t).step c = d.C.cell {ω | c ≤ ratio_scalar_descends s t ω} := by
  obtain ⟨f, g, h⟩ := d.exists_lp_grading_coordinates
  obtain ⟨F, hF, e⟩ :=
    d.shearedFiltration_induction 0 (P := fun s t y => ∃ F : Lp ℝ 2 d.C.ν, F =ᵐ[d.C.ν] ratio_scalar_descends s t ∧ d.C.level2 F = y)
      ⟨0, (Lp.coeFn_zero ..).trans (.of_forall fun ω => by simp [ratio_scalar_descends]), d.C.apply_zero⟩
      (fun s t y s' t' y' ⟨F, hF, e⟩ ⟨F', hF', e'⟩ => ⟨F + F', (Lp.coeFn_add F F').trans
        ((hF.add hF').trans (.of_forall fun ω => by
          simp only [ratio_scalar_descends, Pi.add_apply, NNReal.coe_add, add_mul, Finset.sum_add_distrib]; ring)),
        by rw [d.C.filtration_add, e, e']⟩)
      (fun β c => ⟨(c : ℝ) • f β, (Lp.coeFn_smul _ _).trans (((h β).1.1.const_smul _).trans
        (.of_forall fun ω => by
          rw [ratio_scalar_descends, Finset.sum_eq_single β (fun x _ ne => by simp [Pi.single_eq_of_ne ne]) (by simp)]
          simp)), by rw [d.C.filtration_smul, (h β).1.2.1]; simp⟩)
      (fun β c => ⟨(c : ℝ) • g β, (Lp.coeFn_smul _ _).trans (((h β).2.1.const_smul _).trans
        (.of_forall fun ω => by
          rw [ratio_scalar_descends, Finset.sum_eq_single β (fun x _ ne => by simp [Pi.single_eq_of_ne ne]) (by simp)]
          simp)), by rw [d.C.filtration_smul, (h β).2.2.1]⟩) s t
  rw [← e, d.C.step_level_relation F (measurable_weightedSum s t) hF c]
include d in
private theorem shearedFiltration_add_single (z : σ → ℤ) (β : σ) (c : ℤ) {s t : σ → ℝ≥0} (h : s β ≤ t β) :
    shearedFiltration ζ j E (z + Pi.single β c) s t = shearedFiltration ζ j E z s t := by
  obtain ⟨_, _, hz⟩ := d.ex.zeta
  simp only [shearedFiltration_eq]
  convert hz.shearMatrix (shearFrame z E) (pairedLevelWeights n j s t) (β, false) (β, true) 1 c (by simp) isUnit_one
    (d.nondegenerate_shearFrame z)
    (fun m => by
      unfold EffectiveMixedShimuraModelForm.level2
      exact Finset.sum_le_sum fun i _ => by simp only [pairedLevelWeights]; split_ifs <;> simp_all) using 2
  funext ⟨β', b⟩ ω
  rcases eq_or_ne β' β with rfl | ne
  · cases b <;> simp [shearFrame] <;> ring
  · cases b <;> simp [shearFrame, ne]
include d in
theorem perm_apply_eq_of_fixes_torsion (z : σ → ℤ) {s t : σ → ℝ≥0} (h : s ≤ t) : shearedFiltration ζ j E z s t = shearedFiltration ζ j E 0 s t := by
  have key : ∀ T : Finset σ, shearedFiltration ζ j E (∑ β ∈ T, Pi.single β (z β)) s t = shearedFiltration ζ j E 0 s t := by
    intro T
    induction T using Finset.induction_on with
    | empty => rw [Finset.sum_empty]
    | insert β T hβ ih => rw [Finset.sum_insert hβ, add_comm, d.shearedFiltration_add_single _ β _ (h β), ih]
  simpa [Finset.univ_sum_single] using key Finset.univ
include d in
theorem move (z : σ → ℤ) : ∃ g : W.M.Sub Unit ≃o W.M.Sub Unit, (∀ S, size2 (g S) = size2 S) ∧
    ∀ s t c, g ((shearedFiltration ζ j E 0 s t).step c) = (shearedFiltration ζ j E z s t).step c := by
  obtain ⟨_, _, hz⟩ := d.ex.zeta
  have u0 := d.nondegenerate_shearFrame 0
  have hzProp := d.nondegenerate_shearFrame z
  obtain ⟨g, hg⟩ := conj' u0.1 hzProp.1 fun c => (u0.2 c).trans (hzProp.2 c).symm
  let b : FiniteRankModel.GroupAction2 (finiteRenamingGroup CoordSlot) W.M := ⟨W.act, W.hActDim⟩
  refine ⟨(groupAut b g).1, (groupAut b g).2, fun s t c => ?_⟩
  change (g • shearedFiltration ζ j E 0 s t).step c = _
  have e : (fun α => rename2 g (shearFrame 0 E α)) = shearFrame z E :=
    funext fun α => funext fun ω => congrFun (congrFun hg ω) α
  rw [shearedFiltration_eq, shearedFiltration_eq, hz.hEquivariant _ _ g u0, e]
end GaussianFiltrationData

end AuxiliaryTheory.CoordinateModels.AuxiliaryEstimate
