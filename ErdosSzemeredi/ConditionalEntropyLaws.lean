import ErdosSzemeredi.ConditionalCrossEntropy

/-!
# Entropy decreases under finer conditioning

The conditional law at a coarse observation is still a valid prediction at
a finer observation: on the finer fibre it may assign mass outside the
outcomes actually seen there, but it never assigns total mass greater than one.
The conditional log-loss inequality then gives the data-processing bound.

Source: Alpöge, Anonymous, and Claude, project 03, `P.M90936`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section

namespace ErdosSzemerediTeaching

open ArithmeticResults.SumProduct2 (FiniteDistribution)
open scoped Classical

variable {Ω α β γ : Type}

private def fibreMass (μ : FiniteDistribution Ω) (Y : Ω → β) (y : β) : ℝ :=
  μ.hProb2 (fun z => Y z = y)

private def cellMass (μ : FiniteDistribution Ω) (X : Ω → α) (Y : Ω → β)
    (x : α) (y : β) : ℝ :=
  fibreMass μ (fun z => (X z, Y z)) (x, y)

private def coarseConditionalScore (μ : FiniteDistribution Ω) (X : Ω → α) (Y : Ω → β)
    (x : α) (ω : Ω) : ℝ :=
  cellMass μ X Y x (Y ω) / fibreMass μ Y (Y ω)

private theorem fibreMassNonnegative (μ : FiniteDistribution Ω) (hμ : μ.IsProbability)
    (Y : Ω → β) (y : β) : 0 ≤ fibreMass μ Y y :=
  Finset.sum_nonneg fun z _ => hμ.1 z

private theorem atomWeightLeFibreMass (μ : FiniteDistribution Ω) (hμ : μ.IsProbability)
    (Y : Ω → β) {ω : Ω} (hω : ω ∈ μ.supp) : μ.w ω ≤ fibreMass μ Y (Y ω) :=
  Finset.single_le_sum (f := μ.w) (fun z _ => hμ.1 z) (Finset.mem_filter.mpr ⟨hω, rfl⟩)

private theorem cellMassLeFibreMass (μ : FiniteDistribution Ω) (hμ : μ.IsProbability)
    (X : Ω → α) (Y : Ω → β) (x : α) (y : β) :
    cellMass μ X Y x y ≤ fibreMass μ Y y := by
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun z _ _ => hμ.1 z)
  intro z hz
  simp only [Finset.mem_filter] at hz ⊢
  exact ⟨hz.1, congrArg Prod.snd hz.2⟩

private theorem scoreNonnegative (μ : FiniteDistribution Ω) (hμ : μ.IsProbability)
    (X : Ω → α) (Y : Ω → β) (x : α) (ω : Ω) :
    0 ≤ coarseConditionalScore μ X Y x ω :=
  div_nonneg (fibreMassNonnegative μ hμ _ _) (fibreMassNonnegative μ hμ _ _)

private theorem observedScorePositive (μ : FiniteDistribution Ω) (hμ : μ.IsProbability)
    (X : Ω → α) (Y : Ω → β) {ω : Ω} (hω : ω ∈ μ.supp) (hWeight : 0 < μ.w ω) :
    0 < coarseConditionalScore μ X Y (X ω) ω := by
  have hCell : 0 < cellMass μ X Y (X ω) (Y ω) :=
    hWeight.trans_le (atomWeightLeFibreMass μ hμ (fun z => (X z, Y z)) hω)
  exact div_pos hCell (hCell.trans_le (cellMassLeFibreMass μ hμ X Y (X ω) (Y ω)))

-- Project 03 · P.M90936 · lines 97–163 · adapted using a normalized coarse score
private theorem sumCellMassesOnFibre (μ : FiniteDistribution Ω) (X : Ω → α) (Y : Ω → β)
    (y : β) : (∑ x ∈ (μ.supp.filter (fun z => Y z = y)).image X, cellMass μ X Y x y) =
      fibreMass μ Y y := by
  let fibre := μ.supp.filter (fun z => Y z = y)
  calc
    _ = ∑ x ∈ fibre.image X, ∑ z ∈ fibre.filter (fun z => X z = x), μ.w z := by
      refine Finset.sum_congr rfl fun x _ => ?_
      unfold cellMass fibreMass FiniteDistribution.hProb2
      congr 1
      ext z
      simp only [fibre, Finset.mem_filter, Prod.mk.injEq]
      tauto
    _ = ∑ z ∈ fibre, μ.w z :=
      Finset.sum_fiberwise_of_maps_to (fun z hz => Finset.mem_image_of_mem X hz) _
    _ = _ := rfl

private theorem scoreMassOnCoarseFibre (μ : FiniteDistribution Ω) (X : Ω → α) (Y : Ω → β)
    (ω : Ω) :
    (∑ x ∈ (μ.supp.filter (fun z => Y z = Y ω)).image X, coarseConditionalScore μ X Y x ω) ≤
      1 := by
  -- A fibre listed by the support may still have probability zero.
  by_cases hZero : fibreMass μ Y (Y ω) = 0
  · simp [coarseConditionalScore, hZero]
  · simp only [coarseConditionalScore, div_eq_mul_inv, ← Finset.sum_mul,
      sumCellMassesOnFibre, mul_inv_cancel₀ hZero]
    exact le_rfl

-- Project 03 · P.M90936 · lines 14–38 · adapted regrouping by observation fibres
private theorem partitionEntropyAsAtomCosts (μ : FiniteDistribution Ω) (X : Ω → α) :
    μ.partitionEntropy X =
      ∑ ω ∈ μ.supp, μ.w ω * -Real.log (fibreMass μ X (X ω)) := by
  rw [FiniteDistribution.partitionEntropy,
    ← Finset.sum_fiberwise_of_maps_to (g := X) (t := μ.supp.image X)
      (fun z hz => Finset.mem_image_of_mem X hz)]
  refine Finset.sum_congr rfl fun x _ => ?_
  calc
    Real.negMulLog (fibreMass μ X x) =
        (∑ z ∈ μ.supp.filter (fun z => X z = x), μ.w z) *
          -Real.log (fibreMass μ X x) := by
      change Real.negMulLog (fibreMass μ X x) = fibreMass μ X x * -Real.log (fibreMass μ X x)
      rw [Real.negMulLog]
      ring
    _ = _ := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun z hz => ?_
      rw [(Finset.mem_filter.mp hz).2]

private theorem conditionalEntropyAsCoarseCosts (μ : FiniteDistribution Ω) (hμ : μ.IsProbability)
    (X : Ω → α) (Y : Ω → β) :
    μ.condEntropy X Y =
      ∑ ω ∈ μ.supp, μ.w ω * -Real.log (coarseConditionalScore μ X Y (X ω) ω) := by
  rw [FiniteDistribution.condEntropy, partitionEntropyAsAtomCosts, partitionEntropyAsAtomCosts,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun ω hω => ?_
  by_cases hZero : μ.w ω = 0
  · simp [hZero]
  have hWeight : 0 < μ.w ω := lt_of_le_of_ne (hμ.1 ω) (Ne.symm hZero)
  have hCell : 0 < cellMass μ X Y (X ω) (Y ω) :=
    hWeight.trans_le (atomWeightLeFibreMass μ hμ (fun z => (X z, Y z)) hω)
  have hFibre : 0 < fibreMass μ Y (Y ω) :=
    hWeight.trans_le (atomWeightLeFibreMass μ hμ Y hω)
  change μ.w ω * -Real.log (cellMass μ X Y (X ω) (Y ω)) -
    μ.w ω * -Real.log (fibreMass μ Y (Y ω)) =
    μ.w ω * -Real.log (coarseConditionalScore μ X Y (X ω) ω)
  rw [coarseConditionalScore, Real.log_div hCell.ne' hFibre.ne']
  ring

-- Project 03 · P.M90936 · lines 165–189 · w664001 · adapted
/-- If the fine observation determines the coarse one on the support,
conditioning on the fine observation cannot increase conditional entropy. -/
theorem conditionalEntropyLeOfRefinement (μ : FiniteDistribution Ω) (hμ : μ.IsProbability)
    (X : Ω → α) (Y : Ω → β) (Z : Ω → γ) (hRefinement : μ.IsDeterminedBy Z Y) :
    μ.condEntropy X Z ≤ μ.condEntropy X Y := by
  have hSameScore : ∀ ω ∈ μ.supp, ∀ z ∈ μ.supp, Z ω = Z z →
      ∀ x, coarseConditionalScore μ X Y x ω = coarseConditionalScore μ X Y x z := by
    intro ω hω z hz hSameZ x
    simp only [coarseConditionalScore, hRefinement ω hω z hz hSameZ]
  have hFineScoreMass : ∀ ω ∈ μ.supp,
      (∑ x ∈ (μ.supp.filter (fun z => Z z = Z ω)).image X,
        coarseConditionalScore μ X Y x ω) ≤ 1 := by
    intro ω hω
    have hFibreSubset : μ.supp.filter (fun z => Z z = Z ω) ⊆
        μ.supp.filter (fun z => Y z = Y ω) := by
      intro z hz
      obtain ⟨hSupport, hSameZ⟩ := Finset.mem_filter.mp hz
      exact Finset.mem_filter.mpr ⟨hSupport, hRefinement z hSupport ω hω hSameZ⟩
    -- Restricting the list of outcomes can only remove nonnegative scores.
    exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.image_subset_image hFibreSubset)
      (fun x _ _ => scoreNonnegative μ hμ X Y x ω)).trans (scoreMassOnCoarseFibre μ X Y ω)
  calc
    μ.condEntropy X Z ≤ ∑ ω ∈ μ.supp, μ.w ω * -Real.log (coarseConditionalScore μ X Y (X ω) ω) :=
      conditionalEntropyLeExpectedLogLoss μ X Z (coarseConditionalScore μ X Y) hμ hSameScore
        (fun ω _ x => scoreNonnegative μ hμ X Y x ω) hFineScoreMass
        (fun ω hω hPositive => observedScorePositive μ hμ X Y hω hPositive)
    _ = μ.condEntropy X Y := (conditionalEntropyAsCoarseCosts μ hμ X Y).symm

-- Project 03 · P.M90936 · lines 85–95 · adapted to conditional scores
private theorem conditionalEntropyNonnegative (μ : FiniteDistribution Ω) (hμ : μ.IsProbability)
    (X : Ω → α) (Y : Ω → β) : 0 ≤ μ.condEntropy X Y := by
  rw [conditionalEntropyAsCoarseCosts μ hμ X Y]
  refine Finset.sum_nonneg fun ω hω => ?_
  by_cases hZero : μ.w ω = 0
  · simp [hZero]
  have hWeight : 0 < μ.w ω := lt_of_le_of_ne (hμ.1 ω) (Ne.symm hZero)
  have hMass := hWeight.trans_le (atomWeightLeFibreMass μ hμ Y hω)
  have hScoreLeOne : coarseConditionalScore μ X Y (X ω) ω ≤ 1 :=
    (div_le_one hMass).2 (cellMassLeFibreMass μ hμ X Y (X ω) (Y ω))
  exact mul_nonneg (hμ.1 ω)
    (neg_nonneg.mpr (Real.log_nonpos (observedScorePositive μ hμ X Y hω hWeight).le hScoreLeOne))

-- Project 03 · P.M90936 · lines 49–54 · equal fibres give equal entropy
private theorem entropyEqOfSameFibres (μ : FiniteDistribution Ω) (X : Ω → α) (Y : Ω → β)
    (hSame : ∀ ω ∈ μ.supp, ∀ z ∈ μ.supp, X z = X ω ↔ Y z = Y ω) :
    μ.partitionEntropy X = μ.partitionEntropy Y := by
  rw [partitionEntropyAsAtomCosts, partitionEntropyAsAtomCosts]
  refine Finset.sum_congr rfl fun ω hω => ?_
  have hMass : fibreMass μ X (X ω) = fibreMass μ Y (Y ω) := by
    unfold fibreMass FiniteDistribution.hProb2
    rw [Finset.filter_congr (fun z hz => hSame ω hω z hz)]
  rw [hMass]

-- Project 03 · P.M90936 · lines 196–208 · comparison with a constant observation
private theorem conditionalEntropyOfConstantObservation (μ : FiniteDistribution Ω)
    (hμ : μ.IsProbability) (X : Ω → α) :
    μ.condEntropy X (fun _ => ()) = μ.partitionEntropy X := by
  have hPair : μ.partitionEntropy (fun ω => (X ω, ())) = μ.partitionEntropy X :=
    entropyEqOfSameFibres μ _ _ (by simp)
  have hConstant : μ.partitionEntropy (fun _ : Ω => ()) = 0 := by
    rw [partitionEntropyAsAtomCosts]
    refine Finset.sum_eq_zero fun ω _ => ?_
    have hMass : fibreMass μ (fun _ : Ω => ()) () = 1 := by
      simpa [fibreMass, FiniteDistribution.hProb2] using hμ.2
    simp [hMass]
  rw [FiniteDistribution.condEntropy, hPair, hConstant, sub_zero]

-- Project 03 · P.M90936 · lines 56–83 · adapted using a uniform score
private theorem entropyLeLogOutcomeCount (μ : FiniteDistribution Ω) (hμ : μ.IsProbability)
    (X : Ω → α) : μ.partitionEntropy X ≤ Real.log (μ.supp.image X).card := by
  have hSupport : μ.supp.Nonempty := by
    by_contra hEmpty
    have hMass := hμ.2
    rw [Finset.not_nonempty_iff_eq_empty.mp hEmpty, Finset.sum_empty] at hMass
    exact zero_ne_one hMass
  let n : ℝ := (μ.supp.image X).card
  have hCount : 0 < n := by
    change (0 : ℝ) < ((μ.supp.image X).card : ℝ)
    exact_mod_cast (hSupport.image X).card_pos
  let uniformScore : α → Ω → ℝ := fun _ _ => n⁻¹
  have hCross := conditionalEntropyLeExpectedLogLoss μ X (fun _ => ()) uniformScore hμ
    (fun _ _ _ _ _ _ => rfl) (fun _ _ _ => inv_nonneg.mpr hCount.le) (by
      intro ω _
      simp only [eq_self, Finset.filter_true, uniformScore, Finset.sum_const, nsmul_eq_mul]
      change n * n⁻¹ ≤ 1
      rw [mul_inv_cancel₀ hCount.ne']) (fun _ _ _ => inv_pos.mpr hCount)
  rw [← conditionalEntropyOfConstantObservation μ hμ X]
  calc
    _ ≤ ∑ ω ∈ μ.supp, μ.w ω * -Real.log (uniformScore (X ω) ω) := hCross
    _ = Real.log n := by
      simp only [uniformScore, Real.log_inv, neg_neg, ← Finset.sum_mul, hμ.2, one_mul]

-- Project 03 · P.M90936 · lines 209–213 · adapted
private theorem conditionalEntropyZeroIfDetermined (μ : FiniteDistribution Ω)
    (X : Ω → α) (Y : Ω → β) (hDetermines : μ.IsDeterminedBy Y X) :
    μ.condEntropy X Y = 0 := by
  rw [FiniteDistribution.condEntropy, sub_eq_zero]
  refine entropyEqOfSameFibres μ _ _ fun ω hω z hz => ⟨congrArg Prod.snd, ?_⟩
  intro hSameY
  exact Prod.ext (hDetermines z hz ω hω hSameY) hSameY

-- Project 03 · P.M90936 · lines 214–219 · adapted
private theorem conditionalEntropyChainRule (μ : FiniteDistribution Ω)
    (X : Ω → α) (Y : Ω → β) (Z : Ω → γ) :
    μ.condEntropy (fun ω => (X ω, Z ω)) Y =
      μ.condEntropy Z Y + μ.condEntropy X (fun ω => (Y ω, Z ω)) := by
  have hReorderJoint : μ.partitionEntropy (fun ω => ((X ω, Z ω), Y ω)) =
      μ.partitionEntropy (fun ω => (X ω, (Y ω, Z ω))) := by
    refine entropyEqOfSameFibres μ _ _ fun ω _ z _ => ?_
    simp only [Prod.mk.injEq]
    tauto
  have hReorderObservation : μ.partitionEntropy (fun ω => (Z ω, Y ω)) =
      μ.partitionEntropy (fun ω => (Y ω, Z ω)) := by
    refine entropyEqOfSameFibres μ _ _ fun ω _ z _ => ?_
    simp only [Prod.mk.injEq]
    tauto
  simp only [FiniteDistribution.condEntropy, hReorderJoint, hReorderObservation]
  ring

-- Project 03 · P.M46938 · lines 12–15 · w003576
/-- The six finite-entropy facts in the original sum–product interface. -/
abbrev FiniteEntropyLawsStatement : Prop :=
  ∀ {Ω α β γ : Type} (μ : FiniteDistribution Ω) (X : Ω → α) (Y : Ω → β) (Z : Ω → γ),
    μ.IsProbability →
      0 ≤ μ.condEntropy X Y ∧
      μ.condEntropy X Y ≤ μ.partitionEntropy X ∧
      μ.partitionEntropy X ≤ Real.log (μ.supp.image X).card ∧
      (μ.IsDeterminedBy Z Y → μ.condEntropy X Z ≤ μ.condEntropy X Y) ∧
      (μ.IsDeterminedBy Y X → μ.condEntropy X Y = 0) ∧
      μ.condEntropy (fun ω => (X ω, Z ω)) Y =
        μ.condEntropy Z Y + μ.condEntropy X (fun ω => (Y ω, Z ω))

-- Project 03 · P.M90936 · lines 194–219 · w112242 · adapted
/-- The finite conditional-entropy laws, including monotonicity under
refinement, the log outcome count bound, and the conditional chain rule. -/
theorem finiteEntropyLaws : FiniteEntropyLawsStatement := by
  intro Ω α β γ μ X Y Z hμ
  have hConditioning : μ.condEntropy X Y ≤ μ.partitionEntropy X := by
    rw [← conditionalEntropyOfConstantObservation μ hμ X]
    exact conditionalEntropyLeOfRefinement μ hμ X (fun _ => ()) Y (fun _ _ _ _ _ => rfl)
  exact ⟨conditionalEntropyNonnegative μ hμ X Y, hConditioning, entropyLeLogOutcomeCount μ hμ X,
    conditionalEntropyLeOfRefinement μ hμ X Y Z, conditionalEntropyZeroIfDetermined μ X Y,
    conditionalEntropyChainRule μ X Y Z⟩

end ErdosSzemerediTeaching
