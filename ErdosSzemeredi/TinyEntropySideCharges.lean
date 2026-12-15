import P.Consequences.C.ConditionalEntropyCrossEntropyBound

/-!
# Entropy pays for the prediction kernel's one-side tails

The two-heavy-mode score charges for uncertain observations and for a
miss even on a confident observation. Here a conditional log loss pays
for both charges. A third identity replaces the average reserve deficit
by the actual error probability, including fibres of zero mass.

Source: Alpöge, Anonymous, and Claude, project 03, `P.M79585` 221–272.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section

namespace ErdosSzemerediTeaching

open ArithmeticResults.SumProduct2
open ArithmeticResults.SumProduct2.ConditionalEntropyCrossEntropy
  (cond_entropy_eq_sum_log_diff2 prob_pos_of_positive_weight sum_prob_fibre_inter_le_prob)
open scoped Classical

variable {Ω α G : Type}

-- Project 03 · P.M81364 · lines 12–13 · w460492
/-- Conditional point probability; the ratio is zero on a zero-mass fibre. -/
def sideConditionalProb (μ : FiniteDistribution Ω) (X : Ω → G) (Y : Ω → α)
    (g : G) (b : α) : ℝ :=
  μ.hProb2 (fun ω => X ω = g ∧ Y ω = b) / μ.hProb2 (fun ω => Y ω = b)

-- Project 03 · P.M81364 · lines 15–18 · w850790
/-- Preserve the archive's finite maximizer, including its tie convention. -/
def sideConditionalMode [Nonempty G] (μ : FiniteDistribution Ω)
    (X : Ω → G) (Y : Ω → α) (b : α) : G :=
  if h : (μ.supp.image X).Nonempty then
    Classical.choose (Finset.exists_max_image _ (fun g => sideConditionalProb μ X Y g b) h)
  else Classical.arbitrary G

-- Project 03 · P.M81364 · lines 20–21 · w782589
/-- The probability left over after reserving the modal outcome. -/
def sideConditionalDeficit [Nonempty G] (μ : FiniteDistribution Ω)
    (X : Ω → G) (Y : Ω → α) (b : α) : ℝ :=
  1 - sideConditionalProb μ X Y (sideConditionalMode μ X Y b) b

private theorem scoreTotalLeOne (μ : FiniteDistribution Ω) (hμ : μ.IsProbability)
    (X : Ω → G) (Y : Ω → α) (T : Finset G) (b : α) :
    (∑ g ∈ T, sideConditionalProb μ X Y g b) ≤ 1 := by
  unfold sideConditionalProb
  rw [← Finset.sum_div]
  exact div_le_one_of_le₀ (sum_prob_fibre_inter_le_prob μ hμ.1 X T _)
    (Finset.sum_nonneg fun ω _ => hμ.1 ω)

private theorem scoreOfObservedOutcomePositive (μ : FiniteDistribution Ω) (hμ : μ.IsProbability)
    (X : Ω → G) (Y : Ω → α) {ω : Ω} (hω : ω ∈ μ.supp) (hWeight : 0 < μ.w ω) :
    0 < sideConditionalProb μ X Y (X ω) (Y ω) := by
  exact div_pos (prob_pos_of_positive_weight μ hμ.1 hω hWeight ⟨rfl, rfl⟩)
    (prob_pos_of_positive_weight μ hμ.1 hω hWeight rfl)

private theorem scoreLeOne (μ : FiniteDistribution Ω) (hμ : μ.IsProbability)
    (X : Ω → G) (Y : Ω → α) (g : G) (b : α) : sideConditionalProb μ X Y g b ≤ 1 := by
  simpa only [Finset.sum_singleton] using scoreTotalLeOne μ hμ X Y {g} b

private theorem observedScoreLeModeScore [Nonempty G] (μ : FiniteDistribution Ω)
    (X : Ω → G) (Y : Ω → α) {ω : Ω} (hω : ω ∈ μ.supp) :
    sideConditionalProb μ X Y (X ω) (Y ω) ≤
      sideConditionalProb μ X Y (sideConditionalMode μ X Y (Y ω)) (Y ω) := by
  have hRange : (μ.supp.image X).Nonempty := ⟨X ω, Finset.mem_image_of_mem X hω⟩
  unfold sideConditionalMode
  rw [dite_eq_left hRange]
  exact (Classical.choose_spec (Finset.exists_max_image _ (fun g => sideConditionalProb μ X Y g (Y ω))
    hRange)).2 (X ω) (Finset.mem_image_of_mem X hω)

private theorem scoreOfMissLeDeficit [Nonempty G] (μ : FiniteDistribution Ω)
    (hμ : μ.IsProbability) (X : Ω → G) (Y : Ω → α) {ω : Ω}
    (hMiss : X ω ≠ sideConditionalMode μ X Y (Y ω)) :
    sideConditionalProb μ X Y (X ω) (Y ω) ≤ sideConditionalDeficit μ X Y (Y ω) := by
  have hTwoOutcomes := scoreTotalLeOne μ hμ X Y {X ω, sideConditionalMode μ X Y (Y ω)} (Y ω)
  rw [Finset.sum_pair hMiss] at hTwoOutcomes
  unfold sideConditionalDeficit
  linarith

private theorem conditionalEntropyAsMeanLogLoss (μ : FiniteDistribution Ω) (hμ : μ.IsProbability)
    (X : Ω → G) (Y : Ω → α) :
    μ.condEntropy X Y = ∑ ω ∈ μ.supp, μ.w ω * -Real.log (sideConditionalProb μ X Y (X ω) (Y ω)) := by
  rw [cond_entropy_eq_sum_log_diff2]
  refine Finset.sum_congr rfl fun ω hω => ?_
  by_cases hZero : μ.w ω = 0
  · simp [hZero]
  have hWeight : 0 < μ.w ω := lt_of_le_of_ne (hμ.1 ω) (Ne.symm hZero)
  have hJoint : 0 < μ.hProb2 (fun z => X z = X ω ∧ Y z = Y ω) :=
    prob_pos_of_positive_weight μ hμ.1 hω hWeight ⟨rfl, rfl⟩
  have hFibre : 0 < μ.hProb2 (fun z => Y z = Y ω) :=
    prob_pos_of_positive_weight μ hμ.1 hω hWeight rfl
  rw [sideConditionalProb, Real.log_div hJoint.ne' hFibre.ne']
  ring

-- Project 03 · P.M79585 · lines 221–238 · w112648 · adapted
/-- A miss on a confident fibre costs at least the logarithmic cutoff. -/
theorem confidentMissCostLeConditionalEntropy [Nonempty G] (μ : FiniteDistribution Ω)
    (hμ : μ.IsProbability) (X : Ω → G) (Y : Ω → α) {L δ : ℝ}
    (hCutoff : δ = Real.exp (-L)) :
    L * ∑ ω ∈ μ.supp, μ.w ω *
      (if sideConditionalDeficit μ X Y (Y ω) ≤ δ ∧ X ω ≠ sideConditionalMode μ X Y (Y ω)
        then 1 else 0) ≤ μ.condEntropy X Y := by
  rw [conditionalEntropyAsMeanLogLoss μ hμ X Y, Finset.mul_sum]
  refine Finset.sum_le_sum fun ω hω => ?_
  by_cases hZero : μ.w ω = 0
  · simp [hZero]
  have hWeight : 0 < μ.w ω := lt_of_le_of_ne (hμ.1 ω) (Ne.symm hZero)
  have hPositive := scoreOfObservedOutcomePositive μ hμ X Y hω hWeight
  by_cases hMiss : sideConditionalDeficit μ X Y (Y ω) ≤ δ ∧ X ω ≠ sideConditionalMode μ X Y (Y ω)
  · have hScoreSmall := (scoreOfMissLeDeficit μ hμ X Y hMiss.2).trans hMiss.1
    have hLog := Real.log_le_log hPositive hScoreSmall
    rw [hCutoff, Real.log_exp] at hLog
    simp only [ite_eq_left hMiss, mul_one, mul_comm L (μ.w ω)]
    exact mul_le_mul_of_nonneg_left (by linarith) hWeight.le
  · simp only [ite_eq_right hMiss, mul_zero]
    exact mul_nonneg hWeight.le (neg_nonneg.mpr (Real.log_nonpos hPositive.le (scoreLeOne μ hμ X Y _ _)))

-- Project 03 · P.M79585 · lines 240–256 · w536440 · adapted
/-- A diffuse fibre costs at least the tail threshold at any positive-weight
sample. No positivity assumption on the threshold is needed. -/
theorem diffuseFibreCostLeConditionalEntropy [Nonempty G] (μ : FiniteDistribution Ω)
    (hμ : μ.IsProbability) (X : Ω → G) (Y : Ω → α) {δ : ℝ} :
    δ * ∑ ω ∈ μ.supp, μ.w ω * (if sideConditionalDeficit μ X Y (Y ω) ≤ δ then 0 else 1) ≤
      μ.condEntropy X Y := by
  rw [conditionalEntropyAsMeanLogLoss μ hμ X Y, Finset.mul_sum]
  refine Finset.sum_le_sum fun ω hω => ?_
  by_cases hZero : μ.w ω = 0
  · simp [hZero]
  have hWeight : 0 < μ.w ω := lt_of_le_of_ne (hμ.1 ω) (Ne.symm hZero)
  have hPositive := scoreOfObservedOutcomePositive μ hμ X Y hω hWeight
  by_cases hConfident : sideConditionalDeficit μ X Y (Y ω) ≤ δ
  · simp only [ite_eq_left hConfident, mul_zero]
    exact mul_nonneg hWeight.le (neg_nonneg.mpr (Real.log_nonpos hPositive.le (scoreLeOne μ hμ X Y _ _)))
  · have hModalCap : sideConditionalProb μ X Y (X ω) (Y ω) ≤ 1 - sideConditionalDeficit μ X Y (Y ω) := by
      simpa only [sideConditionalDeficit, sub_sub_cancel] using observedScoreLeModeScore μ X Y hω
    have hTangent := Real.log_le_sub_one_of_pos (hPositive.trans_le hModalCap)
    have hLog := Real.log_le_log hPositive hModalCap
    simp only [ite_eq_right hConfident, mul_one, mul_comm δ (μ.w ω)]
    exact mul_le_mul_of_nonneg_left (by linarith [lt_of_not_ge hConfident]) hWeight.le

-- Project 03 · P.M81364 · lines 89–123 · adapted conditional reserve accounting
private theorem modalDeficitTimesFibreMass [Nonempty G] (μ : FiniteDistribution Ω)
    (hμ : μ.IsProbability) (X : Ω → G) (Y : Ω → α) (b : α) :
    μ.hProb2 (fun ω => Y ω = b) * sideConditionalDeficit μ X Y b =
      μ.hProb2 (fun ω => X ω ≠ sideConditionalMode μ X Y b ∧ Y ω = b) := by
  let mass := μ.hProb2 (fun ω => Y ω = b)
  let modal := μ.hProb2 (fun ω => X ω = sideConditionalMode μ X Y b ∧ Y ω = b)
  let miss := μ.hProb2 (fun ω => X ω ≠ sideConditionalMode μ X Y b ∧ Y ω = b)
  have hSplit : mass = modal + miss := by
    simp only [mass, modal, miss, FiniteDistribution.hProb2, Finset.sum_filter, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun ω _ => ?_
    by_cases hObs : Y ω = b <;> by_cases hMode : X ω = sideConditionalMode μ X Y b <;>
      simp [hObs, hMode]
  change mass * (1 - modal / mass) = miss
  by_cases hMassZero : mass = 0
  · have hModalNonnegative : 0 ≤ modal := Finset.sum_nonneg fun ω _ => hμ.1 ω
    have hMissNonnegative : 0 ≤ miss := Finset.sum_nonneg fun ω _ => hμ.1 ω
    have hMissZero : miss = 0 := by linarith
    simp [hMassZero, hMissZero]
  · calc
      _ = mass - modal := by field_simp [hMassZero]
      _ = miss := by linarith

private theorem restrictedDeficitIsErrorMass [Nonempty G] (μ : FiniteDistribution Ω)
    (hμ : μ.IsProbability) (X : Ω → G) (Y : Ω → α) (active : α → Prop) :
    (∑ ω ∈ μ.supp, μ.w ω * (if active (Y ω) then sideConditionalDeficit μ X Y (Y ω) else 0)) =
      ∑ ω ∈ μ.supp, μ.w ω *
        (if active (Y ω) ∧ X ω ≠ sideConditionalMode μ X Y (Y ω) then 1 else 0) := by
  rw [← Finset.sum_fiberwise_of_maps_to (g := Y) (t := μ.supp.image Y)
    (fun ω hω => Finset.mem_image_of_mem Y hω)]
  conv_rhs =>
    rw [← Finset.sum_fiberwise_of_maps_to (g := Y) (t := μ.supp.image Y)
      (fun ω hω => Finset.mem_image_of_mem Y hω)]
  refine Finset.sum_congr rfl fun b _ => ?_
  let fibre := μ.supp.filter (fun ω => Y ω = b)
  have hLeft : (∑ ω ∈ fibre, μ.w ω *
      (if active (Y ω) then sideConditionalDeficit μ X Y (Y ω) else 0)) =
      μ.hProb2 (fun ω => Y ω = b) * (if active b then sideConditionalDeficit μ X Y b else 0) := by
    change _ = (∑ ω ∈ fibre, μ.w ω) * _
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun ω hω => ?_
    rw [(Finset.mem_filter.mp hω).2]
  have hRight : (∑ ω ∈ fibre, μ.w ω *
      (if active (Y ω) ∧ X ω ≠ sideConditionalMode μ X Y (Y ω) then 1 else 0)) =
      ∑ ω ∈ fibre.filter (fun ω => active b ∧ X ω ≠ sideConditionalMode μ X Y b), μ.w ω := by
    conv_rhs => rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun ω hω => ?_
    rw [(Finset.mem_filter.mp hω).2]
    by_cases hError : active b ∧ X ω ≠ sideConditionalMode μ X Y b <;> simp [hError]
  change (∑ ω ∈ fibre, _) = ∑ ω ∈ fibre, _
  rw [hLeft, hRight]
  by_cases hActive : active b
  · rw [ite_eq_left hActive, modalDeficitTimesFibreMass μ hμ X Y b]
    unfold FiniteDistribution.hProb2
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext ω
    simp only [fibre, Finset.mem_filter, hActive, true_and]
    tauto
  · simp [hActive]

-- Project 03 · P.M79585 · lines 258–272 · w918050 · adapted
/-- The expected reserve charge on confident fibres is exactly
`2 + log 3` times the confident-miss mass. -/
theorem confidentReserveChargeIsErrorCost [Nonempty G] (μ : FiniteDistribution Ω)
    (hμ : μ.IsProbability) (X : Ω → G) (Y : Ω → α) {δ : ℝ} :
    ∑ ω ∈ μ.supp, μ.w ω *
        ((if sideConditionalDeficit μ X Y (Y ω) ≤ δ then 2 * sideConditionalDeficit μ X Y (Y ω) else 0) +
          Real.log 3 * (if sideConditionalDeficit μ X Y (Y ω) ≤ δ ∧ X ω ≠ sideConditionalMode μ X Y (Y ω)
            then 1 else 0)) =
      (2 + Real.log 3) * ∑ ω ∈ μ.supp, μ.w ω *
        (if sideConditionalDeficit μ X Y (Y ω) ≤ δ ∧ X ω ≠ sideConditionalMode μ X Y (Y ω) then 1 else 0) := by
  let active : α → Prop := fun b => sideConditionalDeficit μ X Y b ≤ δ
  let error : Ω → Prop := fun ω => active (Y ω) ∧ X ω ≠ sideConditionalMode μ X Y (Y ω)
  let confidentDeficit (ω : Ω) : ℝ := if active (Y ω) then sideConditionalDeficit μ X Y (Y ω) else 0
  let confidentMiss (ω : Ω) : ℝ := if error ω then 1 else 0
  have hDeficit : (∑ ω ∈ μ.supp, μ.w ω * confidentDeficit ω) =
      ∑ ω ∈ μ.supp, μ.w ω * confidentMiss ω :=
    restrictedDeficitIsErrorMass μ hμ X Y active
  calc
    _ = 2 * (∑ ω ∈ μ.supp, μ.w ω * confidentDeficit ω) +
        Real.log 3 * (∑ ω ∈ μ.supp, μ.w ω * confidentMiss ω) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun ω _ => ?_
      dsimp only [confidentDeficit, confidentMiss, active, error]
      by_cases hCutoff : sideConditionalDeficit μ X Y (Y ω) ≤ δ <;>
        by_cases hMode : X ω = sideConditionalMode μ X Y (Y ω) <;>
        simp [hCutoff, hMode] <;> ring
    _ = _ := by
      rw [hDeficit]
      change _ = (2 + Real.log 3) * (∑ ω ∈ μ.supp, μ.w ω * confidentMiss ω)
      ring

end ErdosSzemerediTeaching
