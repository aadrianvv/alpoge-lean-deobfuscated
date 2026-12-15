import ErdosSzemeredi.CopyDisagreementEntropy
import ErdosSzemeredi.TinyEntropyRefinement
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# An explicit copy-entropy threshold

For a fixed contraction factor, there are two cases. At tiny side
entropy use the labelled-sum predictor and refinement. Otherwise,
the copy-disagreement estimate pays two halves of the target bound.
The final dyadic comparison gives the threshold used by the
effective-height proof.

Source: project 03, `P.M10633` 13–131.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section

namespace ErdosSzemerediTeaching

open ArithmeticResults.SumProduct2
open scoped Classical

-- Project 03 · P.M46938 · lines 17–21 · w652399
/-- The disagreement cap at which the residual entropy contracts. -/
abbrev CopyEntropyContractionAt (ε κ : ℝ) : Prop :=
  ∀ {Ω₁ Ω₂ G α β γ : Type} [AddCommGroup G]
    (μ₁ : FiniteDistribution Ω₁) (μ₂ : FiniteDistribution Ω₂)
    (X : Ω₁ → G) (leftLabel : Ω₁ → α) (Y : Ω₂ → G) (rightLabel : Ω₂ → β)
    (W : Ω₁ × Ω₂ → γ),
    μ₁.IsProbability → μ₂.IsProbability →
    (μ₁.abelianProd μ₂).IsDeterminedBy W (fun ω => (leftLabel ω.1, rightLabel ω.2, X ω.1 + Y ω.2)) →
    ((μ₁.abelianProd μ₂).copyFiltration W).hProb2 (fun p => X p.1.1 ≠ X p.2.1) ≤ κ →
    (μ₁.abelianProd μ₂).condEntropy (fun ω => X ω.1) W ≤
      ε * (μ₁.condEntropy X leftLabel + μ₂.condEntropy Y rightLabel)

-- Project 03 · P.M64160 · line 12 · w761328
/-- The explicit dyadic cap used downstream. -/
abbrev ExplicitDyadicCopyEntropyContraction : Prop :=
  ∀ (s : ℕ) (ε : ℝ), ε ≤ 1 → 1 ≤ ε * s → CopyEntropyContractionAt ε (1 / 2 ^ (50 * s))

/-- The exponential cap chosen in the archive before passing to the dyadic cap. -/
def exponentialCopyThreshold (ε : ℝ) : ℝ := ε ^ 2 * Real.exp (-22 / ε) / 100

-- Project 03 · P.M10633 · lines 13–46 · w261663
/-- At the chosen disagreement cap the additive prediction error costs
at most half of the contraction budget evaluated at the tiny cutoff. -/
theorem copyPredictionErrorLeHalfTinyBudget (ε : ℝ) (hPositive : 0 < ε) (hAtMostOne : ε ≤ 1) :
    exponentialCopyThreshold ε * (1 - Real.log (exponentialCopyThreshold ε)) +
      exponentialCopyThreshold ε * Real.log 2 ≤ ε / 2 * Real.exp (-21 / ε) := by
  let κ := exponentialCopyThreshold ε
  have hκPositive : 0 < κ := by
    dsimp [κ, exponentialCopyThreshold]
    positivity
  have hLogThreshold : Real.log κ = 2 * Real.log ε + -22 / ε - Real.log 100 := by
    dsimp only [κ, exponentialCopyThreshold]
    rw [Real.log_div (by positivity) (by norm_num), Real.log_mul (by positivity) (Real.exp_pos _).ne',
      Real.log_pow, Real.log_exp]
    push_cast
    ring
  have hLogEpsilon := Real.one_sub_inv_le_log_of_pos hPositive
  have hLogHundred : Real.log 100 ≤ 7 * Real.log 2 := by
    have hPower : (7 : ℝ) * Real.log 2 = Real.log (2 ^ 7) := by
      rw [Real.log_pow]
      norm_num
    rw [hPower]
    exact Real.log_le_log (by norm_num) (by norm_num)
  have hInverseAtLeastOne : 1 ≤ ε⁻¹ := (one_le_inv₀ hPositive).2 hAtMostOne
  -- Substitution bounds the log-loss coefficient by 24/ε - 1 + 8 log 2.
  have hCoefficient : 1 - Real.log κ + Real.log 2 ≤ 31 * ε⁻¹ := by
    rw [hLogThreshold, div_eq_mul_inv]
    linarith [Real.log_two_lt_d9]
  have hPrefactor : κ * (31 * ε⁻¹) = 31 / 100 * ε * Real.exp (-22 / ε) := by
    dsimp only [κ, exponentialCopyThreshold]
    field_simp [hPositive.ne']
  have hExponent : Real.exp (-22 / ε) ≤ Real.exp (-21 / ε) :=
    Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (by norm_num) hPositive.le)
  calc
    κ * (1 - Real.log κ) + κ * Real.log 2 = κ * (1 - Real.log κ + Real.log 2) := by ring
    _ ≤ κ * (31 * ε⁻¹) := mul_le_mul_of_nonneg_left hCoefficient hκPositive.le
    _ = 31 / 100 * ε * Real.exp (-22 / ε) := hPrefactor
    _ ≤ 31 / 100 * ε * Real.exp (-21 / ε) := mul_le_mul_of_nonneg_left hExponent (by positivity)
    _ ≤ ε / 2 * Real.exp (-21 / ε) :=
      mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le

-- Project 03 · P.M10633 · lines 53–65 · parameter bounds in w862531
private theorem exponentialThresholdAdmissible (ε : ℝ) (hPositive : 0 < ε) (hAtMostOne : ε ≤ 1) :
    0 < exponentialCopyThreshold ε ∧ exponentialCopyThreshold ε ≤ 1 / 4 ∧
      Real.sqrt (exponentialCopyThreshold ε) ≤ ε / 2 := by
  let κ := exponentialCopyThreshold ε
  have hκPositive : 0 < κ := by
    dsimp [κ, exponentialCopyThreshold]
    positivity
  have hExpAtMostOne : Real.exp (-22 / ε) ≤ 1 :=
    Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (by norm_num) hPositive.le)
  have hκLeSquare : κ ≤ ε ^ 2 / 100 := by
    apply div_le_div_of_nonneg_right _ (by norm_num)
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hExpAtMostOne (sq_nonneg ε)
  have hκSmall : κ ≤ 1 / 4 := by
    calc
      κ ≤ ε ^ 2 / 100 := hκLeSquare
      _ ≤ 1 / 100 := div_le_div_of_nonneg_right
        (by simpa only [one_pow] using pow_le_pow_left₀ hPositive.le hAtMostOne 2) (by norm_num)
      _ ≤ 1 / 4 := by norm_num
  have hSqrtBudget : Real.sqrt κ ≤ ε / 2 := by
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    exact hκLeSquare.trans (by nlinarith [sq_nonneg ε])
  exact ⟨hκPositive, hκSmall, hSqrtBudget⟩

-- Project 03 · P.M10633 · lines 48–79 · w862531
/-- The two entropy regimes meet at the original explicit exponential
threshold, using the previously proved branches on either side. -/
theorem copyEntropyContractsAtExponentialThreshold (ε : ℝ) (hPositive : 0 < ε) (hAtMostOne : ε ≤ 1) :
    CopyEntropyContractionAt ε (exponentialCopyThreshold ε) := by
  have hTinyBranch : TinyEntropyCopyBoundStatement :=
    smallEntropySummandRecoveryFromLaws finiteEntropyLaws
  have hCollisionBranch : CopyDisagreementEntropyBound :=
    entropyBoundFromRareCopyDisagreement finiteEntropyLaws
  obtain ⟨hκPositive, hκSmall, hSqrtBudget⟩ :=
    exponentialThresholdAdmissible ε hPositive hAtMostOne
  intro Ω₁ Ω₂ G α β γ _ μ₁ μ₂ X leftLabel Y rightLabel W h₁ h₂ hDetermines hCopyDisagreement
  let sideEntropy := μ₁.condEntropy X leftLabel + μ₂.condEntropy Y rightLabel
  let tinyCutoff := Real.exp (-21 / ε)
  let κ := exponentialCopyThreshold ε
  by_cases hTiny : sideEntropy < tinyCutoff
  · exact hTinyBranch ε hPositive hAtMostOne μ₁ μ₂ X leftLabel Y rightLabel W
      h₁ h₂ hDetermines hTiny
  · have hCutoffLeSide : tinyCutoff ≤ sideEntropy := le_of_not_gt hTiny
    have hSideNonnegative : 0 ≤ sideEntropy := (Real.exp_pos _).le.trans hCutoffLeSide
    have hCollision := hCollisionBranch κ hκPositive hκSmall μ₁ μ₂ X leftLabel Y rightLabel W
      h₁ h₂ hDetermines hCopyDisagreement
    have hHalfErrorAtCutoff : κ * (1 - Real.log κ) + κ * Real.log 2 ≤ ε / 2 * tinyCutoff :=
      copyPredictionErrorLeHalfTinyBudget ε hPositive hAtMostOne
    have hHalfError : κ * (1 - Real.log κ) + κ * Real.log 2 ≤ ε / 2 * sideEntropy :=
      hHalfErrorAtCutoff.trans (mul_le_mul_of_nonneg_left hCutoffLeSide (by positivity))
    have hHalfTail : Real.sqrt κ * sideEntropy ≤ ε / 2 * sideEntropy :=
      mul_le_mul_of_nonneg_right hSqrtBudget hSideNonnegative
    apply hCollision.trans
    change κ * (1 - Real.log κ) + κ * Real.log 2 + Real.sqrt κ * sideEntropy ≤ ε * sideEntropy
    linarith

-- Project 03 · P.M10633 · lines 82–84 · w635014
/-- Tightening the disagreement cap keeps the same entropy bound. -/
theorem copyEntropyContractsAtSmallerCap {ε κ κ' : ℝ}
    (hBound : CopyEntropyContractionAt ε κ) (hCap : κ' ≤ κ) :
    CopyEntropyContractionAt ε κ' := by
  intro Ω₁ Ω₂ G α β γ _ μ₁ μ₂ X leftLabel Y rightLabel W h₁ h₂ hDetermines hDisagreement
  exact hBound μ₁ μ₂ X leftLabel Y rightLabel W h₁ h₂ hDetermines (hDisagreement.trans hCap)

private theorem dyadicScalePositive (s : ℕ) {ε : ℝ} (hScale : 1 ≤ ε * s) :
    0 < s ∧ 0 < ε := by
  have hs : 0 < s := by
    by_contra! hZero
    have hsZero : s = 0 := by omega
    norm_num [hsZero] at hScale
  refine ⟨hs, ?_⟩
  by_contra! hNonpositive
  have hNonpositiveProduct := mul_nonpos_of_nonpos_of_nonneg hNonpositive (Nat.cast_nonneg s : (0 : ℝ) ≤ s)
  linarith

-- Project 03 · P.M10633 · lines 86–122 · w333274
/-- Of the 50 dyadic powers per step, 32 pay for exponential decay
and 18 pay for the factor `ε²/100`. -/
theorem dyadicCapLeExponentialThreshold (s : ℕ) (ε : ℝ)
    (_hAtMostOne : ε ≤ 1) (hScale : 1 ≤ ε * s) :
    1 / (2 : ℝ) ^ (50 * s) ≤ exponentialCopyThreshold ε := by
  obtain ⟨hs, hPositive⟩ := dyadicScalePositive s hScale
  have hsReal : (0 : ℝ) < s := by exact_mod_cast hs
  have hInverseEpsilon : 1 / ε ≤ (s : ℝ) := by
    rw [div_le_iff₀ hPositive]
    simpa only [mul_comm] using hScale
  have hInverseSteps : 1 / (s : ℝ) ≤ ε := (div_le_iff₀ hsReal).mpr hScale
  have hExpDecay : 1 / (2 : ℝ) ^ (32 * s) ≤ Real.exp (-22 / ε) := by
    have hDyadicLog : 1 / (2 : ℝ) ^ (32 * s) =
        Real.exp (-(((32 * s : ℕ) : ℝ) * Real.log 2)) := by
      rw [Real.exp_neg, Real.exp_nat_mul, Real.exp_log (by norm_num), one_div]
    rw [hDyadicLog, Real.exp_le_exp]
    have hRate : (22 : ℝ) ≤ 32 * Real.log 2 := by linarith [Real.log_two_gt_d9]
    have hRateTimesSteps := mul_le_mul_of_nonneg_right hRate hsReal.le
    have hEpsilonComparison := mul_le_mul_of_nonneg_left hInverseEpsilon (by norm_num : (0 : ℝ) ≤ 22)
    have hRewrite : (-22 : ℝ) / ε = -22 * (1 / ε) := by ring
    rw [hRewrite]
    push_cast
    linarith
  have hPolynomialGrowth : 100 * s ^ 2 ≤ 2 ^ (18 * s) := by
    have hSquareGrowth : s ^ 2 ≤ 2 ^ (2 * s) := by
      rw [pow_mul', pow_two, pow_two]
      exact Nat.mul_le_mul Nat.lt_two_pow_self.le Nat.lt_two_pow_self.le
    calc
      _ ≤ 2 ^ 7 * 2 ^ (2 * s) := Nat.mul_le_mul (by norm_num) hSquareGrowth
      _ = 2 ^ (7 + 2 * s) := (pow_add _ _ _).symm
      _ ≤ 2 ^ (18 * s) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hGrowthReal : (100 : ℝ) * (s : ℝ) ^ 2 ≤ 2 ^ (18 * s) := by exact_mod_cast hPolynomialGrowth
  have hInverseSquare : 1 / (s : ℝ) ^ 2 ≤ ε ^ 2 := by
    rw [← one_div_pow]
    exact pow_le_pow_left₀ (by positivity) hInverseSteps 2
  calc
    1 / (2 : ℝ) ^ (50 * s) = 1 / (2 ^ (18 * s) * 2 ^ (32 * s)) := by
      rw [← pow_add]
      ring_nf
    _ ≤ 1 / (100 * (s : ℝ) ^ 2 * 2 ^ (32 * s)) :=
      one_div_le_one_div_of_le (by positivity) (mul_le_mul_of_nonneg_right hGrowthReal (by positivity))
    _ = 1 / (s : ℝ) ^ 2 * (1 / (2 : ℝ) ^ (32 * s)) / 100 := by field_simp
    _ ≤ exponentialCopyThreshold ε := by
      unfold exponentialCopyThreshold
      gcongr

-- Project 03 · P.M10633 · lines 124–131 · w388857
/-- The explicit dyadic copy-entropy contraction used by the archive's
effective-height assembly. -/
theorem copyEntropyContractsAtDyadicThreshold : ExplicitDyadicCopyEntropyContraction := by
  intro s ε hAtMostOne hScale
  have hPositive := (dyadicScalePositive s hScale).2
  exact @copyEntropyContractsAtSmallerCap ε _ _
    (copyEntropyContractsAtExponentialThreshold ε hPositive hAtMostOne)
    (dyadicCapLeExponentialThreshold s ε hAtMostOne hScale)

end ErdosSzemerediTeaching
