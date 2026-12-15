import ErdosSzemeredi.ConditionalEntropyLaws
import P.Consequences.C.ConditionalEntropyCrossEntropyBound
import P.Consequences.P.PredictionFromCoupledDisagreement
import P.Consequences.R.RestrictedProductMinimumExpectation

/-!
# Entropy when the two conditional copies seldom disagree

Predict the mode with most of the available mass. Use the average of the
two side laws as a fallback; the observed sum determines the second
summand from the first. On an error, the fallback pays the smaller of the
two side log losses, plus a fixed cost. The error-restricted product
inequality is what makes that contribution proportional to a square root.

Adapted from Alpöge, Anonymous, and Claude, project 03, `P.M58859`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section

namespace ErdosSzemerediTeaching

open ArithmeticResults.SumProduct2
open ArithmeticResults.SumProduct2.ConditionalEntropyCrossEntropy
  (cond_entropy_eq_sum_log_diff2 prod_is_probability sum_prob_fibre_inter_le_prob
    prob_pos_of_positive_weight prob_mono6)
open scoped Classical

variable {Ω α β : Type}

-- Project 03 · P.M58859 · lines 39–48 · side fibre scores and sample log losses
private def sideFibre (μ : FiniteDistribution Ω) (Y : Ω → β) (ω : Ω) : ℝ :=
  μ.hProb2 (fun z => Y z = Y ω)

private def sideCell (μ : FiniteDistribution Ω) (X : Ω → α) (Y : Ω → β) (a : α) (ω : Ω) : ℝ :=
  μ.hProb2 (fun z => X z = a ∧ Y z = Y ω)

private def sideScore (μ : FiniteDistribution Ω) (X : Ω → α) (Y : Ω → β) (a : α) (ω : Ω) : ℝ :=
  sideCell μ X Y a ω / sideFibre μ Y ω

private def sideLogLoss (μ : FiniteDistribution Ω) (X : Ω → α) (Y : Ω → β) (ω : Ω) : ℝ :=
  Real.log (sideFibre μ Y ω) - Real.log (sideCell μ X Y (X ω) ω)

private theorem sideScoreNonnegative (μ : FiniteDistribution Ω) (hμ : μ.IsProbability)
    (X : Ω → α) (Y : Ω → β) (a : α) (ω : Ω) : 0 ≤ sideScore μ X Y a ω :=
  div_nonneg (Finset.sum_nonneg fun z _ => hμ.1 z) (Finset.sum_nonneg fun z _ => hμ.1 z)

private theorem observedCellBounds (μ : FiniteDistribution Ω) (hμ : μ.IsProbability)
    (X : Ω → α) (Y : Ω → β) {ω : Ω} (hω : ω ∈ μ.supp) (hWeight : 0 < μ.w ω) :
    0 < sideCell μ X Y (X ω) ω ∧ sideCell μ X Y (X ω) ω ≤ sideFibre μ Y ω :=
  ⟨prob_pos_of_positive_weight μ hμ.1 hω hWeight ⟨rfl, rfl⟩,
    prob_mono6 μ hμ.1 (fun _ hz => hz.2)⟩

private theorem scoreOnObservedOutcome (μ : FiniteDistribution Ω) (hμ : μ.IsProbability)
    (X : Ω → α) (Y : Ω → β) {ω : Ω} (hω : ω ∈ μ.supp) (hWeight : 0 < μ.w ω) :
    0 < sideScore μ X Y (X ω) ω ∧
      Real.log (sideScore μ X Y (X ω) ω) = -sideLogLoss μ X Y ω := by
  obtain ⟨hCell, hLe⟩ := observedCellBounds μ hμ X Y hω hWeight
  have hFibre := hCell.trans_le hLe
  refine ⟨div_pos hCell hFibre, ?_⟩
  rw [sideScore, Real.log_div hCell.ne' hFibre.ne', sideLogLoss]
  ring

private theorem sideLogLossNonnegative (μ : FiniteDistribution Ω) (hμ : μ.IsProbability)
    (X : Ω → α) (Y : Ω → β) {ω : Ω} (hω : ω ∈ μ.supp) (hWeight : 0 < μ.w ω) :
    0 ≤ sideLogLoss μ X Y ω := by
  obtain ⟨hCell, hLe⟩ := observedCellBounds μ hμ X Y hω hWeight
  exact sub_nonneg.mpr (Real.log_le_log hCell hLe)

private theorem sideEntropyIsMeanLoss (μ : FiniteDistribution Ω) (X : Ω → α) (Y : Ω → β) :
    μ.expect2 (sideLogLoss μ X Y) = μ.condEntropy X Y :=
  (cond_entropy_eq_sum_log_diff2 μ X Y).symm

-- Project 03 · P.M58859 · lines 84–101 · normalize on an arbitrary subset of outcomes
private theorem sideScoreSumLeOne (μ : FiniteDistribution Ω) (hμ : μ.IsProbability)
    (X : Ω → α) (Y : Ω → β) (outcomes : Finset α) (ω : Ω) :
    (∑ a ∈ outcomes, sideScore μ X Y a ω) ≤ 1 := by
  by_cases hZero : sideFibre μ Y ω = 0
  · simp [sideScore, hZero]
  have hFibre : 0 < sideFibre μ Y ω :=
    lt_of_le_of_ne (Finset.sum_nonneg fun z _ => hμ.1 z) (Ne.symm hZero)
  unfold sideScore
  rw [← Finset.sum_div]
  exact (div_le_one hFibre).2 (sum_prob_fibre_inter_le_prob μ hμ.1 X outcomes _)

private theorem sideScoreOfReflectedOutcome {G : Type} [AddCommGroup G]
    (μ : FiniteDistribution Ω) (X : Ω → G) (Y : Ω → β) (total a : G) (ω : Ω) :
    sideScore μ X Y (total - a) ω = sideScore μ (fun z => total - X z) Y a ω := by
  unfold sideScore
  congr 1
  unfold sideCell FiniteDistribution.hProb2
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext z
  simp only [Finset.mem_filter]
  constructor
  · rintro ⟨hz, hOutcome, hObs⟩
    refine ⟨hz, ?_, hObs⟩
    rw [hOutcome]
    abel
  · rintro ⟨hz, hOutcome, hObs⟩
    refine ⟨hz, ?_, hObs⟩
    rw [← hOutcome]
    abel

-- Project 03 · P.M58859 · lines 43–44, 102–120 · adapted to a single mixture
private def modeMixture {G : Type} (κ : ℝ) (mode : G) (s₁ s₂ : G → ℝ) (a : G) : ℝ :=
  (if a = mode then 1 - κ else 0) + κ * ((s₁ a + s₂ a) / 2)

private theorem modeMixtureSumLeOne {G : Type} (κ : ℝ) (hκ : 0 ≤ κ) (hκOne : κ ≤ 1)
    (mode : G) (s₁ s₂ : G → ℝ) (outcomes : Finset G)
    (h₁ : (∑ a ∈ outcomes, s₁ a) ≤ 1) (h₂ : (∑ a ∈ outcomes, s₂ a) ≤ 1) :
    (∑ a ∈ outcomes, modeMixture κ mode s₁ s₂ a) ≤ 1 := by
  have hMode : (∑ a ∈ outcomes, if a = mode then 1 - κ else 0) ≤ 1 - κ := by
    rw [Finset.sum_ite_eq']
    split_ifs
    · exact le_rfl
    · linarith
  have hFallback :
      κ * (((∑ a ∈ outcomes, s₁ a) + ∑ a ∈ outcomes, s₂ a) / 2) ≤ κ * ((1 + 1) / 2) :=
    mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (add_le_add h₁ h₂) two_pos.le) hκ
  simp only [modeMixture, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_div]
  linarith

private theorem logLossLeFromOneSide {κ q s : ℝ} (hκ : 0 < κ) (hs : 0 < s)
    (hFloor : κ * (s / 2) ≤ q) : -Real.log q ≤ Real.log 2 - Real.log κ - Real.log s := by
  have hLog := Real.log_le_log (mul_pos hκ (div_pos hs two_pos)) hFloor
  rw [Real.log_mul hκ.ne' (div_pos hs two_pos).ne', Real.log_div hs.ne' two_ne_zero] at hLog
  linarith

-- Project 03 · P.M58859 · lines 159–174 · split the fixed costs from the variable error loss
private theorem separateErrorLoss (μ : FiniteDistribution Ω) (hμ : μ.IsProbability)
    (E : Ω → Prop) (goodCost errorCost : ℝ) (extra : Ω → ℝ) :
    (∑ ω ∈ μ.supp, μ.w ω * (if E ω then errorCost + extra ω else goodCost)) =
      (1 - μ.hProb2 E) * goodCost + μ.hProb2 E * errorCost +
        ∑ ω ∈ μ.supp, μ.w ω * (if E ω then extra ω else 0) := by
  let errWeight : Ω → ℝ := fun ω => if E ω then μ.w ω else 0
  have hErr : (∑ ω ∈ μ.supp, errWeight ω) = μ.hProb2 E := by
    simp only [errWeight, FiniteDistribution.hProb2, Finset.sum_filter]
  have hAtom (ω : Ω) : μ.w ω * (if E ω then errorCost + extra ω else goodCost) =
      (μ.w ω - errWeight ω) * goodCost + errWeight ω * errorCost +
        μ.w ω * (if E ω then extra ω else 0) := by
    by_cases hE : E ω <;> simp [hE, errWeight, mul_add]
  rw [Finset.sum_congr rfl fun ω _ => hAtom ω, Finset.sum_add_distrib, Finset.sum_add_distrib,
    ← Finset.sum_mul, ← Finset.sum_mul, Finset.sum_sub_distrib, hμ.2, hErr]

-- Project 03 · P.M58859 · lines 14–29 · numerical bound on the error budget
private theorem totalCostLeCollisionBudget (p κ S : ℝ) (hError : p ≤ κ)
    (hκ : 0 < κ) (hκSmall : κ ≤ 1 / 4) (hS : 0 ≤ S) :
    (1 - p) * -Real.log (1 - κ) + p * (Real.log 2 - Real.log κ) + Real.sqrt p * (S / 2) ≤
      κ * (1 - Real.log κ) + κ * Real.log 2 + Real.sqrt κ * S := by
  have hHead : 0 < 1 - κ := by linarith
  have hErrorPrice : Real.log κ ≤ Real.log (1 - κ) := Real.log_le_log hκ (by linarith)
  have hLogTwo : 0 ≤ Real.log 2 := Real.log_nonneg one_le_two
  have hTangent := mul_le_mul_of_nonneg_left (Real.one_sub_inv_le_log_of_pos hHead) hHead.le
  have hHeadCost : (1 - κ) * (1 - (1 - κ)⁻¹) = -κ := by field_simp; ring
  rw [hHeadCost] at hTangent
  have hSquareRoot : Real.sqrt p * (S / 2) ≤ Real.sqrt κ * S := by
    have := Real.sqrt_le_sqrt hError
    nlinarith [Real.sqrt_nonneg p, Real.sqrt_nonneg κ]
  have hPrice := mul_le_mul_of_nonneg_right hError (sub_nonneg.mpr hErrorPrice)
  have hPenalty := mul_le_mul_of_nonneg_right hError hLogTwo
  nlinarith

-- Project 03 · P.M46938 · lines 31–36 · w374373
/-- The original conditional-entropy estimate under a cap on copy disagreement. -/
abbrev CopyDisagreementEntropyBound : Prop :=
  ∀ κ : ℝ, 0 < κ → κ ≤ 1 / 4 → ∀ {Ω₁ Ω₂ G α β γ : Type} [AddCommGroup G]
    (μ₁ : FiniteDistribution Ω₁) (μ₂ : FiniteDistribution Ω₂)
    (x : Ω₁ → G) (leftObs : Ω₁ → α) (y : Ω₂ → G) (rightObs : Ω₂ → β)
    (W : Ω₁ × Ω₂ → γ), μ₁.IsProbability → μ₂.IsProbability →
      (μ₁.abelianProd μ₂).IsDeterminedBy W (fun ω => (leftObs ω.1, rightObs ω.2, x ω.1 + y ω.2)) →
      ((μ₁.abelianProd μ₂).copyFiltration W).hProb2 (fun p => x p.1.1 ≠ x p.2.1) ≤ κ →
      (μ₁.abelianProd μ₂).condEntropy (fun ω => x ω.1) W ≤
        κ * (1 - Real.log κ) + κ * Real.log 2 +
          Real.sqrt κ * (μ₁.condEntropy x leftObs + μ₂.condEntropy y rightObs)

-- Project 03 · P.M58859 · lines 31–191 · w907906 · adapted
/-- A mode with a mixed fallback bounds the conditional entropy of the
first summand. The full finite-entropy hypothesis is the archive's interface. -/
theorem entropyBoundFromRareCopyDisagreement :
    FiniteEntropyLawsStatement → CopyDisagreementEntropyBound := by
  intro hL κ hκ hκSmall Ω₁ Ω₂ G α β γ _ μ₁ μ₂ x leftObs y rightObs W hLeft hRight hObserved hCopies
  let μ := μ₁.abelianProd μ₂
  let X : Ω₁ × Ω₂ → G := fun ω => x ω.1
  let total : Ω₁ × Ω₂ → G := fun ω => x ω.1 + y ω.2
  have hμ : μ.IsProbability := prod_is_probability hLeft hRight
  have hHead : 0 < 1 - κ := by linarith
  obtain ⟨mode, hModeError⟩ := CouplingPrediction.exists_predictor_error_le_disagreement μ hμ X W
  let error : Ω₁ × Ω₂ → Prop := fun ω => X ω ≠ mode (W ω)
  -- Use the same error-event decidability in the pointwise and summed bounds.
  let (ω : Ω₁ × Ω₂) : Decidable (error ω) := Classical.propDecidable (error ω)
  let p := μ.hProb2 error
  have hError : p ≤ κ := hModeError.trans hCopies
  let leftLoss := sideLogLoss μ₁ x leftObs
  let rightLoss := sideLogLoss μ₂ y rightObs
  let Q : G → Ω₁ × Ω₂ → ℝ := fun a ω => modeMixture κ (mode (W ω))
    (fun t => sideScore μ₁ x leftObs t ω.1)
    (fun t => sideScore μ₂ y rightObs (total ω - t) ω.2) a

  -- Both side observations and the sum are fixed on each observation fibre.
  have hFibreConstant : ∀ ω ∈ μ.supp, ∀ z ∈ μ.supp, W ω = W z → ∀ a, Q a ω = Q a z := by
    intro ω hω z hz hSame a
    have hData := hObserved ω hω z hz hSame
    simp only [Prod.mk.injEq] at hData
    obtain ⟨hLeftObs, hRightObs, hTotal⟩ := hData
    simp only [Q, modeMixture, sideScore, sideCell, sideFibre, total,
      hSame, hLeftObs, hRightObs, hTotal]
  have hQNonnegative : ∀ ω ∈ μ.supp, ∀ a, 0 ≤ Q a ω := by
    intro ω _ a
    refine add_nonneg ?_ (mul_nonneg hκ.le (div_nonneg ?_ two_pos.le))
    · split_ifs <;> linarith
    · exact add_nonneg (sideScoreNonnegative μ₁ hLeft x leftObs a ω.1)
        (sideScoreNonnegative μ₂ hRight y rightObs (total ω - a) ω.2)
  have hNormalized : ∀ ω ∈ μ.supp,
      (∑ a ∈ (μ.supp.filter (fun z => W z = W ω)).image X, Q a ω) ≤ 1 := by
    intro ω _
    let outcomes := (μ.supp.filter (fun z => W z = W ω)).image X
    have hReflected :
        (∑ a ∈ outcomes, sideScore μ₂ y rightObs (total ω - a) ω.2) ≤ 1 := by
      simp only [sideScoreOfReflectedOutcome]
      exact sideScoreSumLeOne μ₂ hRight (fun z => total ω - y z) rightObs outcomes ω.2
    exact modeMixtureSumLeOne κ hκ.le (by linarith) (mode (W ω)) _ _ outcomes
      (sideScoreSumLeOne μ₁ hLeft x leftObs outcomes ω.1) hReflected

  have hPositiveAtom (ω : Ω₁ × Ω₂) (hω : ω ∈ μ.supp) (hWeight : 0 < μ.w ω) :
      ω.1 ∈ μ₁.supp ∧ ω.2 ∈ μ₂.supp ∧ 0 < μ₁.w ω.1 ∧ 0 < μ₂.w ω.2 := by
    obtain ⟨hSuppLeft, hSuppRight⟩ := Finset.mem_product.mp hω
    change 0 < μ₁.w ω.1 * μ₂.w ω.2 at hWeight
    rcases mul_pos_iff.mp hWeight with hPos | hNeg
    · exact ⟨hSuppLeft, hSuppRight, hPos.1, hPos.2⟩
    · exact False.elim (not_lt_of_ge (hLeft.1 ω.1) hNeg.1)
  have hTrueScore (ω : Ω₁ × Ω₂) (hω : ω ∈ μ.supp) (hWeight : 0 < μ.w ω) :
      0 < sideScore μ₁ x leftObs (X ω) ω.1 ∧ 0 < sideScore μ₂ y rightObs (y ω.2) ω.2 := by
    obtain ⟨hSL, hSR, hPL, hPR⟩ := hPositiveAtom ω hω hWeight
    exact ⟨(scoreOnObservedOutcome μ₁ hLeft x leftObs hSL hPL).1,
      (scoreOnObservedOutcome μ₂ hRight y rightObs hSR hPR).1⟩
  have hReflection (ω : Ω₁ × Ω₂) : total ω - X ω = y ω.2 := by dsimp [total, X]; abel
  have hQPositive : ∀ ω ∈ μ.supp, 0 < μ.w ω → 0 < Q (X ω) ω := by
    intro ω hω hWeight
    obtain ⟨hTrueLeft, hTrueRight⟩ := hTrueScore ω hω hWeight
    simp only [Q, modeMixture, hReflection]
    refine add_pos_of_nonneg_of_pos ?_ (mul_pos hκ (div_pos (add_pos hTrueLeft hTrueRight) two_pos))
    split_ifs <;> linarith
  have hCross := conditionalEntropyLeExpectedLogLoss μ X W Q hμ hFibreConstant hQNonnegative
    hNormalized hQPositive

  -- On a mode hit the spike pays the fixed head cost. On a miss either side
  -- law can pay for the actual summand, so their smaller loss controls it.
  have hPointwise (ω : Ω₁ × Ω₂) (hω : ω ∈ μ.supp) :
      μ.w ω * -Real.log (Q (X ω) ω) ≤
        μ.w ω * (if error ω then Real.log 2 - Real.log κ + min (leftLoss ω.1) (rightLoss ω.2)
          else -Real.log (1 - κ)) := by
    by_cases hZero : μ.w ω = 0
    · simp [hZero]
    have hWeight : 0 < μ.w ω := lt_of_le_of_ne (hμ.1 ω) (Ne.symm hZero)
    obtain ⟨hSL, hSR, hPL, hPR⟩ := hPositiveAtom ω hω hWeight
    obtain ⟨hTrueLeft, hLogLeft⟩ := scoreOnObservedOutcome μ₁ hLeft x leftObs hSL hPL
    obtain ⟨hTrueRight, hLogRight⟩ := scoreOnObservedOutcome μ₂ hRight y rightObs hSR hPR
    refine mul_le_mul_of_nonneg_left ?_ hWeight.le
    by_cases hMode : X ω = mode (W ω)
    · have hSpike : 1 - κ ≤ Q (X ω) ω := by
        simp only [Q, modeMixture, ite_eq_left hMode, hReflection]
        have hFallback := mul_nonneg hκ.le (div_nonneg (add_nonneg hTrueLeft.le hTrueRight.le) two_pos.le)
        linarith
      have hNoError : ¬ error ω := fun h => h hMode
      rw [ite_eq_right hNoError]
      exact neg_le_neg (Real.log_le_log hHead hSpike)
    · have hLeftFloor : κ * (sideScore μ₁ x leftObs (X ω) ω.1 / 2) ≤ Q (X ω) ω := by
        simp only [Q, modeMixture, ite_eq_right hMode, zero_add, hReflection]
        exact mul_le_mul_of_nonneg_left
          (div_le_div_of_nonneg_right (le_add_of_nonneg_right hTrueRight.le) two_pos.le) hκ.le
      have hRightFloor : κ * (sideScore μ₂ y rightObs (y ω.2) ω.2 / 2) ≤ Q (X ω) ω := by
        simp only [Q, modeMixture, ite_eq_right hMode, zero_add, hReflection]
        exact mul_le_mul_of_nonneg_left
          (div_le_div_of_nonneg_right (le_add_of_nonneg_left hTrueLeft.le) two_pos.le) hκ.le
      have hUseLeft := logLossLeFromOneSide hκ hTrueLeft hLeftFloor
      have hUseRight := logLossLeFromOneSide hκ hTrueRight hRightFloor
      change Real.log (sideScore μ₁ x leftObs (X ω) ω.1) = -leftLoss ω.1 at hLogLeft
      change Real.log (sideScore μ₂ y rightObs (y ω.2) ω.2) = -rightLoss ω.2 at hLogRight
      rw [hLogLeft] at hUseLeft
      rw [hLogRight] at hUseRight
      have hIsError : error ω := hMode
      rw [ite_eq_left hIsError, add_min]
      exact le_min (by linarith) (by linarith)

  let S := μ₁.condEntropy x leftObs + μ₂.condEntropy y rightObs
  have hS : 0 ≤ S := add_nonneg (hL μ₁ x leftObs leftObs hLeft).1 (hL μ₂ y rightObs rightObs hRight).1
  have hTail := ProductMinimumBound.expect_min_indicator_le_sqrt_prob μ₁ μ₂ hLeft hRight
    leftLoss rightLoss (fun _ hω hw => sideLogLossNonnegative μ₁ hLeft x leftObs hω hw)
    (fun _ hω hw => sideLogLossNonnegative μ₂ hRight y rightObs hω hw) error
  rw [sideEntropyIsMeanLoss, sideEntropyIsMeanLoss] at hTail
  calc
    μ.condEntropy X W ≤ ∑ ω ∈ μ.supp, μ.w ω * -Real.log (Q (X ω) ω) := hCross
    _ ≤ _ := Finset.sum_le_sum hPointwise
    _ = _ := separateErrorLoss μ hμ error (-Real.log (1 - κ)) (Real.log 2 - Real.log κ)
      (fun ω => min (leftLoss ω.1) (rightLoss ω.2))
    _ ≤ (1 - p) * -Real.log (1 - κ) + p * (Real.log 2 - Real.log κ) + Real.sqrt p * (S / 2) :=
      add_le_add (le_refl ((1 - p) * -Real.log (1 - κ) + p * (Real.log 2 - Real.log κ))) hTail
    _ ≤ _ := totalCostLeCollisionBudget p κ S hError hκ hκSmall hS

end ErdosSzemerediTeaching
