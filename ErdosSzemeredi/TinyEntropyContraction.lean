import ErdosSzemeredi.TinyEntropyProductAverage
import ErdosSzemeredi.TinyEntropyBudget

/-!
# Close the tiny-entropy estimate on the labelled sum

Choose the cutoff from the requested contraction factor, then pay the
five averaged charges with the two side entropies. The observation here
is exactly the two labels and the sum, not an arbitrary refinement.

Source: project 03, `P.M79585` 41–43, 276–298 and 347–364.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section

namespace ErdosSzemerediTeaching

open ArithmeticResults.SumProduct2
open ArithmeticResults.SumProduct2.ConditionalEntropyCrossEntropy
  (cond_entropy_eq_sum_log_diff2 prob_pos_of_positive_weight)
open scoped Classical

-- Project 03 · P.M79585 · lines 41–43 · w214101
private theorem expNegLeReciprocal {t : ℝ} (hPositive : 0 < t) : Real.exp (-t) ≤ 1 / t := by
  rw [Real.exp_neg, inv_eq_one_div]
  exact one_div_le_one_div_of_le hPositive (by linarith [Real.add_one_le_exp t])

-- Project 03 · P.M79585 · lines 282–298 · calibration inside w647240
/-- Calibrate the confident-fibre threshold for the chosen contraction factor.
The square pays the numerical charges; the cube is the original entropy cutoff. -/
private theorem tinyEntropyCutoffOfEpsilon {ε : ℝ} (hPositive : 0 < ε) (hAtMostOne : ε ≤ 1) :
    let L : ℝ := 7 / ε
    let δ : ℝ := Real.exp (-L)
    7 ≤ L ∧ L * ε = 7 ∧ 0 < δ ∧ δ ≤ 1 / 4 ∧
      Real.exp (-21 / ε) = δ ^ 3 ∧ δ ^ 2 ≤ ε / 14 := by
  dsimp only
  set L : ℝ := 7 / ε with hScaleDef
  set δ : ℝ := Real.exp (-L) with hCutoffDef
  have hScaleLarge : 7 ≤ L := by
    rw [hScaleDef, le_div_iff₀ hPositive]
    linarith
  have hScalePositive : 0 < L := by linarith
  have hScale : L * ε = 7 := by
    rw [hScaleDef]
    exact div_mul_cancel₀ _ hPositive.ne'
  have hCutoffQuarter : δ ≤ 1 / 4 := calc
    δ ≤ 1 / L := by simpa only [hCutoffDef] using expNegLeReciprocal hScalePositive
    _ ≤ 1 / 7 := one_div_le_one_div_of_le (by norm_num) hScaleLarge
    _ ≤ 1 / 4 := by norm_num
  have hCutoffCube : Real.exp (-21 / ε) = δ ^ 3 := by
    rw [hCutoffDef, ← Real.exp_nat_mul]
    congr 1
    rw [hScaleDef]
    push_cast
    ring
  have hCutoffSquared : δ ^ 2 ≤ ε / 14 := calc
    δ ^ 2 = Real.exp (-(2 * L)) := by
      rw [hCutoffDef, ← Real.exp_nat_mul]
      congr 1
      push_cast
      ring
    _ ≤ 1 / (2 * L) := expNegLeReciprocal (by linarith)
    _ = ε / 14 := by
      rw [hScaleDef]
      field_simp [hPositive.ne']
      norm_num
  exact ⟨hScaleLarge, hScale, hCutoffDef ▸ Real.exp_pos _, hCutoffQuarter, hCutoffCube, hCutoffSquared⟩

-- Project 03 · P.M79585 · lines 353–354 · log-loss expansion used at the cutpoint
private theorem sideEntropyIsMeanObservedLogLoss {Ω G A : Type} (μ : FiniteDistribution Ω)
    (hμ : μ.IsProbability) (X : Ω → G) (label : Ω → A) :
    μ.condEntropy X label = μ.expect2 (observedLogLoss μ X label) := by
  rw [cond_entropy_eq_sum_log_diff2, FiniteDistribution.expect2]
  refine Finset.sum_congr rfl fun ω hω => ?_
  rcases (hμ.1 ω).eq_or_lt with hZero | hPositive
  · simp only [← hZero, zero_mul]
  have hJoint := prob_pos_of_positive_weight μ hμ.1 hω hPositive
    (E := fun z => X z = X ω ∧ label z = label ω) ⟨rfl, rfl⟩
  have hFibre := prob_pos_of_positive_weight μ hμ.1 hω hPositive
    (E := fun z => label z = label ω) rfl
  rw [observedLogLoss, sideConditionalProb, Real.log_div hJoint.ne' hFibre.ne']
  ring

-- Project 03 · P.M79585 · lines 355–358 · nonnegative miss masses
private theorem confidentMissMeanNonnegative {Ω G A : Type} [Nonempty G] (μ : FiniteDistribution Ω)
    (hμ : μ.IsProbability) (X : Ω → G) (label : Ω → A) (δ : ℝ) :
    0 ≤ μ.expect2 (confidentMissIndicator μ X label δ) := by
  refine Finset.sum_nonneg fun ω _ => mul_nonneg (hμ.1 ω) ?_
  unfold confidentMissIndicator
  split <;> norm_num

-- Project 03 · P.M79585 · lines 276–364 · w647240 · retained product estimate
/-- With very small side entropies, observing both labels and the sum
reduces the left summand's residual entropy to at most the prescribed
fraction of their total. The two entropy nonnegativity inputs are kept. -/
theorem labelledSumEntropyContractsOfTinySides {Ω₁ Ω₂ G α β : Type} [AddCommGroup G]
    {ε : ℝ} (hPositive : 0 < ε) (hAtMostOne : ε ≤ 1)
    (μ₁ : FiniteDistribution Ω₁) (μ₂ : FiniteDistribution Ω₂)
    (X : Ω₁ → G) (leftLabel : Ω₁ → α) (Y : Ω₂ → G) (rightLabel : Ω₂ → β)
    (h₁ : μ₁.IsProbability) (h₂ : μ₂.IsProbability)
    (hH₁ : 0 ≤ μ₁.condEntropy X leftLabel) (hH₂ : 0 ≤ μ₂.condEntropy Y rightLabel)
    (hTiny : μ₁.condEntropy X leftLabel + μ₂.condEntropy Y rightLabel < Real.exp (-21 / ε)) :
    (μ₁.abelianProd μ₂).condEntropy (fun ω => X ω.1)
        (fun ω => (leftLabel ω.1, rightLabel ω.2, X ω.1 + Y ω.2)) ≤
      ε * (μ₁.condEntropy X leftLabel + μ₂.condEntropy Y rightLabel) := by
  let L : ℝ := 7 / ε
  let δ : ℝ := Real.exp (-L)
  obtain ⟨hScaleLarge, hScale, hCutoffPositive, hCutoffQuarter, hCutoffCube, hCutoffSquared⟩ :=
    tinyEntropyCutoffOfEpsilon hPositive hAtMostOne
  have hL : 1 ≤ L := (by norm_num : (1 : ℝ) ≤ 7).trans hScaleLarge
  have hδOne : δ ≤ 1 := hCutoffQuarter.trans (by norm_num)
  have hThreshold : δ = Real.exp (-L) := rfl
  let H₁ := μ₁.condEntropy X leftLabel
  let H₂ := μ₂.condEntropy Y rightLabel
  let p₁ := μ₁.expect2 (confidentMissIndicator μ₁ X leftLabel δ)
  let p₂ := μ₂.expect2 (confidentMissIndicator μ₂ Y rightLabel δ)
  let q₁ := μ₁.expect2 (diffuseFibreIndicator μ₁ X leftLabel δ)
  let q₂ := μ₂.expect2 (diffuseFibreIndicator μ₂ Y rightLabel δ)
  have hTinyCube : H₁ + H₂ < δ ^ 3 := hCutoffCube ▸ hTiny
  have hMiss₁ : L * p₁ ≤ H₁ := confidentMissCostLeConditionalEntropy μ₁ h₁ X leftLabel hThreshold
  have hMiss₂ : L * p₂ ≤ H₂ := confidentMissCostLeConditionalEntropy μ₂ h₂ Y rightLabel hThreshold
  have hDiffuse₁ : δ * q₁ ≤ H₁ := diffuseFibreCostLeConditionalEntropy μ₁ h₁ X leftLabel
  have hDiffuse₂ : δ * q₂ ≤ H₂ := diffuseFibreCostLeConditionalEntropy μ₂ h₂ Y rightLabel
  have hp₁ : 0 ≤ p₁ := confidentMissMeanNonnegative μ₁ h₁ X leftLabel δ
  have hp₂ : 0 ≤ p₂ := confidentMissMeanNonnegative μ₂ h₂ Y rightLabel δ
  have hLoss₁ : μ₁.expect2 (observedLogLoss μ₁ X leftLabel) = H₁ :=
    (sideEntropyIsMeanObservedLogLoss μ₁ h₁ X leftLabel).symm
  have hLoss₂ : μ₂.expect2 (observedLogLoss μ₂ Y rightLabel) = H₂ :=
    (sideEntropyIsMeanObservedLogLoss μ₂ h₂ Y rightLabel).symm
  have hReserve₁ : μ₁.expect2 (confidentReserveCharge μ₁ X leftLabel δ) = (2 + Real.log 3) * p₁ :=
    confidentReserveChargeIsErrorCost μ₁ h₁ X leftLabel
  have hReserve₂ : μ₂.expect2 (confidentReserveCharge μ₂ Y rightLabel δ) = (2 + Real.log 3) * p₂ :=
    confidentReserveChargeIsErrorCost μ₂ h₂ Y rightLabel
  have hAveraged := labelledSumEntropyLeFiveAveragedCharges μ₁ μ₂ X leftLabel Y rightLabel h₁ h₂
    (δ := δ) hCutoffQuarter
  rw [hLoss₁, hLoss₂, hReserve₁, hReserve₂] at hAveraged
  exact hAveraged.trans (tinyEntropyChargesFitBudget hScale hL hCutoffPositive hδOne hCutoffSquared
    hH₁ hH₂ hTinyCube hMiss₁ hMiss₂ hDiffuse₁ hDiffuse₂ hp₁ hp₂)

end ErdosSzemerediTeaching
