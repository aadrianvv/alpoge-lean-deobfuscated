import RationalAbc.LocalEstimate.ThresholdExtensionInput
import RationalAbc.LocalEstimate.GaussianCouplings
import RationalAbc.LocalEstimate.ThresholdRegression

/-!
# The threshold step for a shifted pair of residues

Project 11, P.M86419. At digit j = j β use three selectors, the first
coordinate at levels j and j + 1, and the second at level 1. Denote by
Z their sum under ζ. We construct Ξ β c as the step of Z at c.

The covariance kernel for matching labels is κ times the smaller
level. This gives Z variance (4j + 2)κ, with covariances (2j + 1)κ
and κ against the two observed coordinates. Their variances are
both (j + 1)κ. The regression error therefore has variance
2κ j/(j + 1), bounded by 2κ. A Gaussian tail bound for the error
gives the factor exp(−s²/(4κ)), including the case j = 0.

The archive builds a Gaussian model from block data. Here GaussianData
supplies that model, the formula for Y and two block identities.
The argument below proves splitting, containment and the tail bound
for the new step. None of those conclusions are fields of GaussianData.
-/

noncomputable section
open MeasureTheory ProbabilityTheory RationalAbcReading.Lifts
open RationalAbcReading.LocalEstimate (flattenPairs pairPredictor pair_threshold_tail)
open scoped NNReal BigOperators
namespace RationalAbcReading.LocalGeometry.PrimeGeometry.Estimates
open LinearSystems LinearSystems.Coordinates LinearSystems.Sampling
open LinearSystems.Coordinates.GaussianGrid LinearSystems.Coordinates.GaussianGrid.Selectors
open LinearSystems.ValuedSpace MetricCone

section Threshold
variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : PrimeModel p} {n : ℕ}
  {ζ : ResidueGeometry.ResidueFamily W n} {κ : ℝ}
  {σ : Type} [Fintype σ] [DecidableEq σ] {j : σ → ℕ}
  {E : σ × Bool → Sample → ZMod (p ^ n)} (d : GaussianData ζ κ j E)

-- In place of the block and opposite-pair calculations at lines 23–53,
-- read a single coordinate from the untwisted Gaussian model. This uses
-- the supplied formula for Y and the model's own zero_eq_cell law.
omit [Fact p.Prime] [NeZero p] [Fintype σ] [DecidableEq σ] in
private theorem twist_zero (E : σ × Bool → Sample → ZMod (p ^ n)) :
    twistResidues 0 E = E := by
  funext ⟨β, b⟩
  cases b <;> simp [twistResidues]

private theorem first_cell (β : σ) (a : ℝ) :
    d.gaussianModel.C.cell {ω | a ≤ (ω β).1} =
      (ζ E (levelSelector n (β, false) (j β + 1))).step a := by
  have weights : pairedWeights n j (Pi.single β 1) 0 =
      levelSelector n (β, false) (j β + 1) := by
    funext ⟨⟨γ, b⟩, i⟩
    cases b <;> by_cases e : γ = β <;> simp [pairedWeights, levelSelector, e]
  have value : weightedSum (Pi.single β 1) 0 = fun ω : PairSample σ => (ω β).1 := by
    funext ω
    rw [weightedSum, Finset.sum_eq_single_of_mem β (Finset.mem_univ _)]
    · simp
    · intro γ _ h
      simp [Pi.single_eq_of_ne h]
  have h := d.gaussianModel.zero_eq_cell (Pi.single β 1) 0 a
  rw [d.Y_eq] at h
  change (ζ (twistResidues 0 E) (pairedWeights n j (Pi.single β 1) 0)).step a = _ at h
  rw [twist_zero, weights, value] at h
  exact h.symm

private theorem second_cell (β : σ) (a : ℝ) :
    d.gaussianModel.C.cell {ω | a ≤ (ω β).2} =
      (ζ E (levelSelector n (β, true) (j β + 1))).step a := by
  have weights : pairedWeights n j 0 (Pi.single β 1) =
      levelSelector n (β, true) (j β + 1) := by
    funext ⟨⟨γ, b⟩, i⟩
    cases b <;> by_cases e : γ = β <;> simp [pairedWeights, levelSelector, e]
  have value : weightedSum 0 (Pi.single β 1) = fun ω : PairSample σ => (ω β).2 := by
    funext ω
    rw [weightedSum, Finset.sum_eq_single_of_mem β (Finset.mem_univ _)]
    · simp
    · intro γ _ h
      simp [Pi.single_eq_of_ne h]
  have h := d.gaussianModel.zero_eq_cell 0 (Pi.single β 1) a
  rw [d.Y_eq] at h
  change (ζ (twistResidues 0 E) (pairedWeights n j 0 (Pi.single β 1))).step a = _ at h
  rw [twist_zero, weights, value] at h
  exact h.symm

-- Lines 54–66. Only the positive superlevel identities are needed to
-- produce the L² coordinates, so P.M64333:13 suffices here.
private def flatCells : MeasureLattice (σ × Bool → ℝ) (W.M.Sub Unit) :=
  d.gaussianModel.C.pushforward (flattenPairs σ) (flattenPairs σ).measurable

private theorem coordinate_lifts : ∃ f : σ × Bool → Lp ℝ 2 (flatCells d).ν,
    (∀ q, f q =ᵐ[(flatCells d).ν] fun x => x q) ∧
      ∀ q, (flatCells d).levelFiltration (f q) = ζ E (levelSelector n q (j q.1 + 1)) := by
  have cells : ∀ q a, (flatCells d).cell {x | a ≤ x q} =
      (ζ E (levelSelector n q (j q.1 + 1))).step a := by
    rintro ⟨β, _ | _⟩ a
    · exact first_cell d β a
    · exact second_cell d β a
  have mem := fun q => CellConstruction.memLp_of_cell_eq_step (flatCells d)
    (measurable_pi_apply q) (cells q)
  refine ⟨fun q => (mem q).toLp _, fun q => (mem q).coeFn_toLp, fun q => ?_⟩
  exact LatticeFiltration.ext (funext fun a =>
    ((flatCells d).step_levelFiltration _ (measurable_pi_apply q) (mem q).coeFn_toLp a).trans
      (cells q a))

-- Lines 68–86. The selectors have diagonal Gram matrix.
include d in
private theorem weighted_gaussian (w : (σ × Bool) × Fin n → ℝ≥0) (a : σ × Bool → ℝ≥0) (b : ℝ≥0) :
    CenteredGaussian (b • ζ E w ⊞₂ ShiftedBoxEstimate.coneSum Finset.univ fun q => a q • ζ E (levelSelector n q (j q.1 + 1))) := by
  have h := d.linear
  simp only [← h.smul E _ _ d.uniform, ← apply_sum h d.uniform, ← h.add E _ _ d.uniform]
  exact d.normal _

include d in
private theorem coordinate_covariance (q q' : σ × Bool) :
    coneInner (ζ E (levelSelector n q (j q.1 + 1))) (ζ E (levelSelector n q' (j q'.1 + 1))) =
      if q = q' then (j q.1 + 1) * κ else 0 := by
  have h := d.linear
  rw [coneInner_levelSelector h d.uniform _ _ (d.lt _) (d.lt _)]
  split_ifs with e
  · simp [e]
  · rfl

private def thresholdWeights (n : ℕ) (j : σ → ℕ) (β : σ) : (σ × Bool) × Fin n → ℝ≥0 :=
  levelSelector n (β, false) (j β) + levelSelector n (β, true) 1 + levelSelector n (β, false) (j β + 1)

-- Lines 88–99. Mapping from the blocks has already been absorbed into
-- shiftFiltration. The last selector is an L² coordinate, so adding it
-- preserves splitting over every cell.
include d in
private theorem shift_add_first (β : σ) :
    shiftFiltration ζ j E β ⊞₂ ζ E (levelSelector n (β, false) (j β + 1)) =
      ζ E (thresholdWeights n j β) := by
  change (ζ E (levelSelector n (β, false) (j β)) ⊞₂ ζ E (levelSelector n (β, true) 1)) ⊞₂ _ = _
  rw [thresholdWeights, d.linear.add E _ _ d.uniform,
    d.linear.add E _ _ d.uniform]

private theorem threshold_flat_respects (β : σ) (a : ℝ) :
    (flatCells d).RespectsCells ((ζ E (thresholdWeights n j β)).step a) := fun F hF => by
  obtain ⟨f, -, hLevel⟩ := coordinate_lifts d
  rw [← shift_add_first d, ← hLevel (β, false)]
  exact ((flatCells d).shift_add_and_respectsCells
    (z := shiftFiltration ζ j E β)
    (fun b G hG => d.shift_respects β b _ ((flattenPairs σ).measurable hG))
    (f (β, false)) 0).2 a F hF

-- Lines 111–145. The predictor and its variance are the scalar results
-- from lines 101–109 and 147–153 in ThresholdRegression.
include d in
private theorem selector_threshold_pairing (β : σ) (q : σ × Bool) {i : ℕ} (hi : i ≤ n) :
    coneInner (ζ E (levelSelector n q i)) (ζ E (thresholdWeights n j β)) =
      (if q = (β, false) then (min i (j β) : ℕ) * κ else 0) +
        (if q = (β, true) then (min i 1 : ℕ) * κ else 0) +
        if q = (β, false) then (min i (j β + 1) : ℕ) * κ else 0 := by
  have h := d.linear
  rw [thresholdWeights, coneInner_apply_add h d.uniform, coneInner_apply_add h d.uniform, coneInner_levelSelector h d.uniform _ _ hi (d.lt β).le,
    coneInner_levelSelector h d.uniform _ _ hi ((Nat.zero_le _).trans_lt (d.lt β)), coneInner_levelSelector h d.uniform _ _ hi (d.lt β)]

include d in
private theorem threshold_covariance (β : σ) (q : σ × Bool) :
    coneInner (ζ E (levelSelector n q (j q.1 + 1))) (ζ E (thresholdWeights n j β)) =
      pairPredictor j β q * ((j q.1 + 1) * κ) := by
  rw [selector_threshold_pairing d β q (d.lt _), pairPredictor, Pi.add_apply, Pi.single_apply, Pi.single_apply]
  by_cases h₁ : q = (β, false)
  · simp [h₁]
    field_simp
    ring
  · by_cases h₂ : q = (β, true)
    · simp [h₂]
      field_simp
    · simp [h₁, h₂]

include d in
private theorem threshold_variance (β : σ) : coneNorm (ζ E (thresholdWeights n j β)) ^ 2 = (4 * j β + 2) * κ := by
  have h := d.linear
  rw [← coneInner_self]
  nth_rw 2 [thresholdWeights]
  rw [coneInner_apply_add h d.uniform, coneInner_apply_add h d.uniform]
  simp only [coneInner_comm (ζ E (thresholdWeights n j β))]
  rw [selector_threshold_pairing d β _ (d.lt β).le, selector_threshold_pairing d β _ ((Nat.zero_le _).trans_lt (d.lt β)),
    selector_threshold_pairing d β _ (d.lt β)]
  simp
  ring

-- Lines 155–166. Transfer splitting back to pairs. Only containment
-- uses shift_sum, which replaces shiftFiltration plus the first selector
-- by that selector plus the twisted filtration at z β = p ^ j β.
private theorem threshold_respects (β : σ) (c : ℝ) :
    d.gaussianModel.C.RespectsCells ((ζ E (thresholdWeights n j β)).step c) := fun F hF => by
  have h := threshold_flat_respects d β c ((flattenPairs σ).symm ⁻¹' F)
    ((flattenPairs σ).symm.measurable hF)
  have back : flattenPairs σ ⁻¹' ((flattenPairs σ).symm ⁻¹' F) = F := by ext; simp
  change _ = _ ⊓ d.gaussianModel.C.cell (flattenPairs σ ⁻¹' _) ⊔
    _ ⊓ d.gaussianModel.C.cell (flattenPairs σ ⁻¹' _ᶜ) at h
  rwa [Set.preimage_compl, back] at h

private theorem threshold_contains (β : σ) (c c' : ℝ) :
    d.gaussianModel.C.cell {ω | c ≤ (ω β).1} ⊓
        d.gaussianModel.Y (Pi.single β (p ^ j β)) (Pi.single β 1) 0 c' ≤
      (ζ E (thresholdWeights n j β)).step (c + c') := by
  rw [d.Y_eq, first_cell d, ← shift_add_first d, ← d.shift_sum]
  exact LatticeFiltration.inf_le_step_box _ _ c c'

-- Lines 168–192. Construct the joint measure here, supply the covariance
-- identities proved above and pull the bound back along flattenPairs.
private theorem threshold_tail (β : σ) (A : Set (PairSample σ)) (c s : ℝ)
    (hA : MeasurableSet A) (hs : 0 ≤ s)
    (h : ∀ ω ∈ A, (ω β).1 + (j β * (ω β).1 + (ω β).2) / (j β + 1) + s ≤ c) :
    subspaceLength (d.gaussianModel.C.cell A ⊓ (ζ E (thresholdWeights n j β)).step c) ≤
      Real.exp (-s ^ 2 / (4 * κ)) * d.gaussianModel.C.ν.real A := by
  obtain ⟨f, hf, hLevel⟩ := coordinate_lifts d
  obtain ⟨μ, _, fst, hRect, law⟩ :=
    exists_gaussian_coupling (flatCells d) hf hLevel (threshold_flat_respects d β)
      (weighted_gaussian d _)
  have back : flattenPairs σ ⁻¹' ((flattenPairs σ).symm ⁻¹' A) = A := by ext; simp
  have hA' := (flattenPairs σ).symm.measurable hA
  have tail := pair_threshold_tail μ β d.pos (j := j)
    (cov := fun q r => coneInner (ζ E (levelSelector n q (j q.1 + 1)))
      (ζ E (levelSelector n r (j r.1 + 1))))
    (cross := fun q => coneInner (ζ E (levelSelector n q (j q.1 + 1)))
      (ζ E (thresholdWeights n j β)))
    (total := coneNorm (ζ E (thresholdWeights n j β)) ^ 2)
    (coordinate_covariance d) (threshold_covariance d β) (threshold_variance d β)
    law hA' hs (c := c) fun x hx => h _ hx
  rw [hRect _ _ hA', fst, show (flatCells d).ν =
    d.gaussianModel.C.ν.map (flattenPairs σ) from rfl,
    map_measureReal_apply (flattenPairs σ).measurable hA',
    show (flatCells d).cell _ = d.gaussianModel.C.cell (flattenPairs σ ⁻¹' _) from rfl,
    back] at tail
  exact tail

end Threshold

/-- Project 11, P.M86419:196–201, specialized to the displayed GaussianData
interface. The model and the two shift identities remain inputs from
P.M73559 and P.M16955. The argument at lines 23–66 changes to the
single-coordinate cell calculation above. The three new obligations
are proved on that same model, so the final equality is reflexive. -/
theorem threshold_extension : ThresholdExtensionInput := fun _ _ _ _ n ζ _ _ _ _ j E d =>
  ⟨{ d.gaussianModel with
    Ξ := fun β c => (ζ E (thresholdWeights n j β)).step c
    respects_cells := threshold_respects d
    inf_le := threshold_contains d
    tail := threshold_tail d }, rfl⟩

end RationalAbcReading.LocalGeometry.PrimeGeometry.Estimates
