import ErdosSzemeredi.ConditionalCrossEntropy
import ErdosSzemeredi.TinyEntropyPrediction
import ErdosSzemeredi.TinyEntropySideCharges

/-!
# Average the tiny-entropy predictor under the product law

Given both labels and the sum, predict the left summand with the
two-heavy-mode score. Apply conditional log loss, bound each observed
loss by five charges, then average the cross terms by independence.

Source: project 03, `P.M79585` 12–26, 200–215 and 299–346.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section

namespace ErdosSzemerediTeaching

open ArithmeticResults.SumProduct2
open ArithmeticResults.SumProduct2.ConditionalEntropyCrossEntropy
  (prob_pos_of_positive_weight sum_prob_fibre_inter_le_prob)
open scoped Classical

variable {Ω₁ Ω₂ : Type}

-- Project 03 · P.M79585 · lines 12–19 · w038500
private theorem independentProductIsProbability {μ₁ : FiniteDistribution Ω₁}
    {μ₂ : FiniteDistribution Ω₂} (h₁ : μ₁.IsProbability) (h₂ : μ₂.IsProbability) :
    (μ₁.abelianProd μ₂).IsProbability := by
  refine ⟨fun ω => mul_nonneg (h₁.1 ω.1) (h₂.1 ω.2), ?_⟩
  simp only [FiniteDistribution.abelianProd, Finset.sum_product, ← Finset.mul_sum, h₂.2, mul_one]
  exact h₁.2

-- Project 03 · P.M79585 · lines 21–26 · w749618
private theorem independentProductAverage {μ₁ : FiniteDistribution Ω₁}
    {μ₂ : FiniteDistribution Ω₂} (f : Ω₁ → ℝ) (g : Ω₂ → ℝ) :
    (μ₁.abelianProd μ₂).expect2 (fun ω => f ω.1 * g ω.2) = μ₁.expect2 f * μ₂.expect2 g := by
  simp only [FiniteDistribution.expect2, FiniteDistribution.abelianProd]
  rw [Finset.sum_product, Finset.sum_mul_sum]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring

-- Project 03 · P.M79585 · lines 200–215 · w841149
/-- Each cross charge factors into two separate means. A one-sided
charge is unchanged by averaging over the other probability law. -/
theorem fiveChargesAverageOverIndependentPair {μ₁ : FiniteDistribution Ω₁}
    {μ₂ : FiniteDistribution Ω₂} (h₁ : μ₁.IsProbability) (h₂ : μ₂.IsProbability)
    (diffuseLeft lossLeft reserveLeft : Ω₁ → ℝ)
    (lossRight diffuseRight reserveRight missRight : Ω₂ → ℝ) :
    (μ₁.abelianProd μ₂).expect2
      (fun ω => diffuseLeft ω.1 * lossRight ω.2 + lossLeft ω.1 * diffuseRight ω.2 +
        reserveLeft ω.1 + reserveRight ω.2 + 2 * lossLeft ω.1 * missRight ω.2) =
    μ₁.expect2 diffuseLeft * μ₂.expect2 lossRight + μ₁.expect2 lossLeft * μ₂.expect2 diffuseRight +
      μ₁.expect2 reserveLeft + μ₂.expect2 reserveRight + 2 * μ₁.expect2 lossLeft * μ₂.expect2 missRight := by
  have hAverageOneLeft : μ₁.expect2 (fun _ => 1) = 1 := by
    simpa only [FiniteDistribution.expect2, mul_one] using h₁.2
  have hAverageOneRight : μ₂.expect2 (fun _ => 1) = 1 := by
    simpa only [FiniteDistribution.expect2, mul_one] using h₂.2
  have hLeftReserve : (μ₁.abelianProd μ₂).expect2 (fun ω => reserveLeft ω.1) =
      μ₁.expect2 reserveLeft := by
    simpa only [mul_one, hAverageOneRight] using
      (independentProductAverage (μ₁ := μ₁) (μ₂ := μ₂) reserveLeft (fun _ => 1))
  have hRightReserve : (μ₁.abelianProd μ₂).expect2 (fun ω => reserveRight ω.2) =
      μ₂.expect2 reserveRight := by
    simpa only [one_mul, hAverageOneLeft] using
      (independentProductAverage (μ₁ := μ₁) (μ₂ := μ₂) (fun _ => 1) reserveRight)
  rw [← independentProductAverage diffuseLeft lossRight, ← independentProductAverage lossLeft diffuseRight,
    ← hLeftReserve, ← hRightReserve, mul_assoc (2 : ℝ), ← independentProductAverage lossLeft missRight]
  simp only [FiniteDistribution.expect2, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun ω _ => by ring

section Summand

variable {G α β : Type}

-- Project 03 · P.M79585 · lines 320–331 · let-bound quantities
/-- The surprisal of the observed outcome under its conditional point law. -/
def observedLogLoss {Ω A : Type} (μ : FiniteDistribution Ω) (X : Ω → G) (label : Ω → A)
    (ω : Ω) : ℝ :=
  -Real.log (sideConditionalProb μ X label (X ω) (label ω))

/-- The indicator that the conditional law has too much mass off its mode. -/
def diffuseFibreIndicator [Nonempty G] {Ω A : Type} (μ : FiniteDistribution Ω) (X : Ω → G)
    (label : Ω → A) (δ : ℝ) (ω : Ω) : ℝ :=
  if sideConditionalDeficit μ X label (label ω) ≤ δ then 0 else 1

/-- The indicator of a mode miss on a fibre below the diffuse threshold. -/
def confidentMissIndicator [Nonempty G] {Ω A : Type} (μ : FiniteDistribution Ω) (X : Ω → G)
    (label : Ω → A) (δ : ℝ) (ω : Ω) : ℝ :=
  if sideConditionalDeficit μ X label (label ω) ≤ δ ∧
      X ω ≠ sideConditionalMode μ X label (label ω) then 1 else 0

/-- The reserved-mass penalty on a confident fibre, including an extra log-loss on a miss. -/
def confidentReserveCharge [Nonempty G] {Ω A : Type} (μ : FiniteDistribution Ω) (X : Ω → G)
    (label : Ω → A) (δ : ℝ) (ω : Ω) : ℝ :=
  (if sideConditionalDeficit μ X label (label ω) ≤ δ
    then 2 * sideConditionalDeficit μ X label (label ω) else 0) +
  Real.log 3 * confidentMissIndicator μ X label δ ω

-- Project 03 · P.M81364 · lines 24–42, 56–72, 82–87
-- The kernel needs the conditional law's admissibility on every label,
-- but positivity only on actual samples of positive weight.
private theorem sideLawSubprobability {Ω A : Type} (μ : FiniteDistribution Ω) (hμ : μ.IsProbability)
    (X : Ω → G) (label : Ω → A) (b : A) (T : Finset G) :
    (∑ g ∈ T, sideConditionalProb μ X label g b) ≤ 1 := by
  unfold sideConditionalProb
  rw [← Finset.sum_div]
  exact div_le_one_of_le₀ (sum_prob_fibre_inter_le_prob μ hμ.1 X T _)
    (Finset.sum_nonneg fun ω _ => hμ.1 ω)

private theorem sideLawBounds {Ω A : Type} (μ : FiniteDistribution Ω) (hμ : μ.IsProbability)
    (X : Ω → G) (label : Ω → A) (g : G) (b : A) :
    0 ≤ sideConditionalProb μ X label g b ∧ sideConditionalProb μ X label g b ≤ 1 := by
  refine ⟨?_, ?_⟩
  · exact div_nonneg (Finset.sum_nonneg fun ω _ => hμ.1 ω) (Finset.sum_nonneg fun ω _ => hμ.1 ω)
  · simpa only [Finset.sum_singleton] using sideLawSubprobability μ hμ X label b {g}

private theorem sideLawAtPositiveSample {Ω A : Type} (μ : FiniteDistribution Ω) (hμ : μ.IsProbability)
    (X : Ω → G) (label : Ω → A) {ω : Ω} (hω : ω ∈ μ.supp) (hWeight : 0 < μ.w ω) :
    0 < sideConditionalProb μ X label (X ω) (label ω) :=
  div_pos (prob_pos_of_positive_weight μ hμ.1 hω hWeight ⟨rfl, rfl⟩)
    (prob_pos_of_positive_weight μ hμ.1 hω hWeight rfl)

private theorem sideLawOnMiss [Nonempty G] {Ω A : Type} (μ : FiniteDistribution Ω) (hμ : μ.IsProbability)
    (X : Ω → G) (label : Ω → A) {ω : Ω}
    (hMiss : X ω ≠ sideConditionalMode μ X label (label ω)) :
    sideConditionalProb μ X label (X ω) (label ω) ≤ sideConditionalDeficit μ X label (label ω) := by
  have hTwoScores :=
    sideLawSubprobability μ hμ X label (label ω) {X ω, sideConditionalMode μ X label (label ω)}
  rw [Finset.sum_pair hMiss] at hTwoScores
  unfold sideConditionalDeficit
  linarith

-- Project 03 · P.M79585 · lines 299–346 · local bound in w647240
/-- Bound the residual entropy after observing both labels and the sum.
The five averaged charges are exposed before they are bounded by the
one-side entropies; the only cutoff hypothesis at this step is `δ ≤ 1/4`. -/
theorem labelledSumEntropyLeFiveAveragedCharges [AddCommGroup G] (μ₁ : FiniteDistribution Ω₁)
    (μ₂ : FiniteDistribution Ω₂) (X : Ω₁ → G) (leftLabel : Ω₁ → α)
    (Y : Ω₂ → G) (rightLabel : Ω₂ → β) (h₁ : μ₁.IsProbability) (h₂ : μ₂.IsProbability)
    {δ : ℝ} (hCutoff : δ ≤ 1 / 4) :
    (μ₁.abelianProd μ₂).condEntropy (fun ω => X ω.1)
        (fun ω => (leftLabel ω.1, rightLabel ω.2, X ω.1 + Y ω.2)) ≤
      μ₁.expect2 (diffuseFibreIndicator μ₁ X leftLabel δ) * μ₂.expect2 (observedLogLoss μ₂ Y rightLabel) +
      μ₁.expect2 (observedLogLoss μ₁ X leftLabel) * μ₂.expect2 (diffuseFibreIndicator μ₂ Y rightLabel δ) +
      μ₁.expect2 (confidentReserveCharge μ₁ X leftLabel δ) +
      μ₂.expect2 (confidentReserveCharge μ₂ Y rightLabel δ) +
      2 * μ₁.expect2 (observedLogLoss μ₁ X leftLabel) * μ₂.expect2 (confidentMissIndicator μ₂ Y rightLabel δ) := by
  let μ := μ₁.abelianProd μ₂
  let target (ω : Ω₁ × Ω₂) : G := X ω.1
  let observe (ω : Ω₁ × Ω₂) : α × β × G :=
    (leftLabel ω.1, rightLabel ω.2, X ω.1 + Y ω.2)
  let score (g : G) (obs : α × β × G) : ℝ :=
    tinyEntropyPredictionScore δ
      (sideConditionalDeficit μ₁ X leftLabel obs.1)
      (sideConditionalDeficit μ₂ Y rightLabel obs.2.1)
      (sideConditionalMode μ₁ X leftLabel obs.1)
      (sideConditionalMode μ₂ Y rightLabel obs.2.1)
      (fun a => sideConditionalProb μ₁ X leftLabel a obs.1)
      (fun b => sideConditionalProb μ₂ Y rightLabel b obs.2.1) obs.2.2 g
  let cost (ω : Ω₁ × Ω₂) : ℝ :=
    diffuseFibreIndicator μ₁ X leftLabel δ ω.1 * observedLogLoss μ₂ Y rightLabel ω.2 +
    observedLogLoss μ₁ X leftLabel ω.1 * diffuseFibreIndicator μ₂ Y rightLabel δ ω.2 +
    confidentReserveCharge μ₁ X leftLabel δ ω.1 + confidentReserveCharge μ₂ Y rightLabel δ ω.2 +
    2 * observedLogLoss μ₁ X leftLabel ω.1 * confidentMissIndicator μ₂ Y rightLabel δ ω.2
  have hProduct := independentProductIsProbability h₁ h₂
  have hLeftLaw := sideLawBounds μ₁ h₁ X leftLabel
  have hRightLaw := sideLawBounds μ₂ h₂ Y rightLabel
  have hLeftDeficit (b : α) : 0 ≤ sideConditionalDeficit μ₁ X leftLabel b :=
    sub_nonneg.mpr (hLeftLaw (sideConditionalMode μ₁ X leftLabel b) b).2
  have hRightDeficit (b : β) : 0 ≤ sideConditionalDeficit μ₂ Y rightLabel b :=
    sub_nonneg.mpr (hRightLaw (sideConditionalMode μ₂ Y rightLabel b) b).2
  -- A positive product weight gives a positive observed score on each side.
  have hObservedLaws (ω : Ω₁ × Ω₂) (hω : ω ∈ μ.supp) (hWeight : 0 < μ.w ω) :
      0 < sideConditionalProb μ₁ X leftLabel (X ω.1) (leftLabel ω.1) ∧
      0 < sideConditionalProb μ₂ Y rightLabel (Y ω.2) (rightLabel ω.2) := by
    have hMem := Finset.mem_product.mp hω
    have hLeftWeight : 0 < μ₁.w ω.1 := by
      by_contra! hZero
      exact (not_lt_of_ge (mul_nonpos_of_nonpos_of_nonneg hZero (h₂.1 ω.2))) hWeight
    have hRightWeight : 0 < μ₂.w ω.2 := by
      by_contra! hZero
      exact (not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos (h₁.1 ω.1) hZero)) hWeight
    exact ⟨sideLawAtPositiveSample μ₁ h₁ X leftLabel hMem.1 hLeftWeight,
      sideLawAtPositiveSample μ₂ h₂ Y rightLabel hMem.2 hRightWeight⟩
  have hMissCap (a : Ω₁) (hMiss : X a ≠ sideConditionalMode μ₁ X leftLabel (leftLabel a)) :
      sideConditionalProb μ₁ X leftLabel (X a) (leftLabel a) ≤
        sideConditionalDeficit μ₁ X leftLabel (leftLabel a) :=
    sideLawOnMiss μ₁ h₁ X leftLabel hMiss
  have hLogLoss : μ.condEntropy target observe ≤ μ.expect2 (fun ω => -Real.log (score (target ω) (observe ω))) := by
    apply conditionalEntropyLeExpectedLogLoss μ target observe (fun g ω => score g (observe ω)) hProduct
    · intro ω _ z _ hSame g
      rw [hSame]
    · intro ω _ g
      exact tinyEntropyScoreNonnegative hCutoff (hLeftDeficit _) (hRightDeficit _)
        (fun a => (hLeftLaw a _).1) (fun b => (hRightLaw b _).1) _ g
    · intro ω _
      exact tinyEntropyScoreSumLeOne hCutoff (hLeftDeficit _) (hRightDeficit _)
        (fun a => (hLeftLaw a _).1) (fun T => sideLawSubprobability μ₁ h₁ X leftLabel _ T)
        (fun T => sideLawSubprobability μ₂ h₂ Y rightLabel _ T) _ _
    · intro ω hω hWeight
      have hObserved := hObservedLaws ω hω hWeight
      exact tinyEntropyObservedScorePositive hCutoff (hRightDeficit _)
        hObserved.1 hObserved.2 (hMissCap ω.1)
  have hAverageCost : μ.expect2 (fun ω => -Real.log (score (target ω) (observe ω))) ≤ μ.expect2 cost := by
    apply Finset.sum_le_sum
    intro ω hω
    rcases (hProduct.1 ω).eq_or_lt with hZero | hWeight
    · have hZeroWeight : μ.w ω = 0 := hZero.symm
      simp only [hZeroWeight, zero_mul, le_refl]
    have hObserved := hObservedLaws ω hω hWeight
    apply mul_le_mul_of_nonneg_left _ hWeight.le
    simpa only [score, target, observe, cost, diffuseFibreIndicator, observedLogLoss,
      confidentReserveCharge, confidentMissIndicator, mul_one, one_mul] using
      (tinyEntropyScoreLogLoss (leftMode := sideConditionalMode μ₁ X leftLabel (leftLabel ω.1))
        (rightMode := sideConditionalMode μ₂ Y rightLabel (rightLabel ω.2))
        hCutoff (hLeftDeficit (leftLabel ω.1)) (hRightDeficit (rightLabel ω.2)) hObserved.1
        (hLeftLaw (X ω.1) (leftLabel ω.1)).2 hObserved.2
        (hRightLaw (Y ω.2) (rightLabel ω.2)).2 (hMissCap ω.1))
  exact (hLogLoss.trans hAverageCost).trans_eq
    (fiveChargesAverageOverIndependentPair h₁ h₂
      (diffuseFibreIndicator μ₁ X leftLabel δ) (observedLogLoss μ₁ X leftLabel)
      (confidentReserveCharge μ₁ X leftLabel δ) (observedLogLoss μ₂ Y rightLabel)
      (diffuseFibreIndicator μ₂ Y rightLabel δ) (confidentReserveCharge μ₂ Y rightLabel δ)
      (confidentMissIndicator μ₂ Y rightLabel δ))

end Summand

end ErdosSzemerediTeaching
