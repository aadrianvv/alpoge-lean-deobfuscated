import P.Consequences.E.EntropySumProductStateDefinitions

/-!
# A half-density estimate for tagged conditional copies

The observed value depends on the first two coordinates, not on the tag (third
coordinate). After fixing a compatible pair of base points, every tag pair has
the same weight. If at least half the tags are admissible at an eligible base
point, requiring an admissible first tag costs at most a factor of two.

Adapted from the Alpöge–Anonymous–Claude archive, project-03, `P.M48111` 13–67.
The archive's probability and conditional-copy definitions come from `P.M77800`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3

namespace ErdosSzemerediTeaching

open ArithmeticResults.SumProduct2 (FiniteDistribution)
open scoped Classical

variable {Ω₁ Ω₂ Tag γ : Type}

private def baseOf (x : Ω₁ × Ω₂ × Tag) : Ω₁ × Ω₂ := (x.1, x.2.1)

private def attachTag (p : Ω₁ × Ω₂) (tag : Tag) : Ω₁ × Ω₂ × Tag := (p.1, p.2, tag)

private def separateTags (x : (Ω₁ × Ω₂ × Tag) × (Ω₁ × Ω₂ × Tag)) :
    ((Ω₁ × Ω₂) × (Ω₁ × Ω₂)) × (Tag × Tag) :=
  ((baseOf x.1, baseOf x.2), (x.1.2.2, x.2.2.2))

private def restoreTags (x : ((Ω₁ × Ω₂) × (Ω₁ × Ω₂)) × (Tag × Tag)) :
    (Ω₁ × Ω₂ × Tag) × (Ω₁ × Ω₂ × Tag) :=
  (attachTag x.1.1 x.2.1, attachTag x.1.2 x.2.2)

private noncomputable def commonObservationPairs (A : Finset Ω₁) (B : Finset Ω₂)
    (W : Ω₁ × Ω₂ → γ) : Finset ((Ω₁ × Ω₂) × (Ω₁ × Ω₂)) :=
  ((A ×ˢ B) ×ˢ (A ×ˢ B)).filter (fun p => W p.1 = W p.2)

private noncomputable def taggedCopyLaw (A : Finset Ω₁) (B : Finset Ω₂) (C : Finset Tag)
    (W : Ω₁ × Ω₂ → γ) : FiniteDistribution ((Ω₁ × Ω₂ × Tag) × (Ω₁ × Ω₂ × Tag)) :=
  (FiniteDistribution.uniform2 (A ×ˢ B ×ˢ C)).copyFiltration (fun ω => W (baseOf ω))

-- Project 03 · P.M48111 · lines 13–33 · w717247 · adapted
/-- The sum over tagged conditional copies is a sum over compatible base pairs
and two freely chosen tags. -/
theorem sumOverTaggedConditionalCopies (A : Finset Ω₁) (B : Finset Ω₂) (C : Finset Tag)
    (W : Ω₁ × Ω₂ → γ) (f : (Ω₁ × Ω₂ × Tag) × (Ω₁ × Ω₂ × Tag) → ℝ) :
    (∑ x ∈ ((FiniteDistribution.uniform2 (A ×ˢ B ×ˢ C)).copyFiltration
        (fun ω => W (ω.1, ω.2.1))).supp, f x) =
      ∑ p ∈ ((A ×ˢ B) ×ˢ (A ×ˢ B)).filter (fun p => W p.1 = W p.2),
        ∑ c ∈ C, ∑ d ∈ C, f ((p.1.1, p.1.2, c), (p.2.1, p.2.2, d)) := by
  let basePairs := commonObservationPairs A B W
  have hReindex :
      (∑ x ∈ (taggedCopyLaw A B C W).supp, f x) =
        ∑ y ∈ basePairs ×ˢ (C ×ˢ C), f (restoreTags y) := by
    refine Finset.sum_nbij' separateTags restoreTags ?_ ?_ (fun _ _ => rfl) (fun _ _ => rfl)
      (fun _ _ => rfl)
    · intro x hx
      change x ∈ ((A ×ˢ B ×ˢ C) ×ˢ (A ×ˢ B ×ˢ C)).filter
        (fun p => W (baseOf p.1) = W (baseOf p.2)) at hx
      have hFull := Finset.mem_filter.mp hx
      simp only [basePairs, commonObservationPairs, separateTags, baseOf,
        Finset.mem_filter, Finset.mem_product] at hFull ⊢
      tauto
    · intro y hy
      change restoreTags y ∈ ((A ×ˢ B ×ˢ C) ×ˢ (A ×ˢ B ×ˢ C)).filter
        (fun p => W (baseOf p.1) = W (baseOf p.2))
      apply Finset.mem_filter.mpr
      simp only [basePairs, commonObservationPairs, restoreTags, attachTag, baseOf,
        Finset.mem_filter, Finset.mem_product] at hy ⊢
      tauto
  calc
    _ = ∑ y ∈ basePairs ×ˢ (C ×ˢ C), f (restoreTags y) := hReindex
    _ = _ := by
      rw [Finset.sum_product]
      exact Finset.sum_congr rfl fun p _ => by
        rw [Finset.sum_product]
        rfl

-- Project 03 · P.M48111 · lines 42–53 · adapted probability reindexing
private noncomputable def weightForBase (A : Finset Ω₁) (B : Finset Ω₂) (C : Finset Tag)
    (W : Ω₁ × Ω₂ → γ) (p : Ω₁ × Ω₂) : ℝ :=
  (1 / ((A ×ˢ B ×ˢ C).card : ℝ) * (1 / ((A ×ˢ B ×ˢ C).card : ℝ))) /
    (FiniteDistribution.uniform2 (A ×ˢ B ×ˢ C)).hProb2 (fun ω => W (baseOf ω) = W p)

private theorem weightForBaseNonnegative (A : Finset Ω₁) (B : Finset Ω₂) (C : Finset Tag)
    (W : Ω₁ × Ω₂ → γ) (p : Ω₁ × Ω₂) : 0 ≤ weightForBase A B C W p := by
  unfold weightForBase
  refine div_nonneg (by positivity) ?_
  unfold FiniteDistribution.hProb2
  exact Finset.sum_nonneg fun ω _ => by
    change 0 ≤ (1 : ℝ) / (A ×ˢ B ×ˢ C).card
    positivity

private noncomputable def eventWeight (event : Prop) (weight : ℝ) : ℝ :=
  @ite ℝ event (Classical.propDecidable event) weight 0

private theorem taggedEventProbabilityAsRows (A : Finset Ω₁) (B : Finset Ω₂) (C : Finset Tag)
    (W : Ω₁ × Ω₂ → γ) (E : (Ω₁ × Ω₂ × Tag) × (Ω₁ × Ω₂ × Tag) → Prop) :
    (taggedCopyLaw A B C W).hProb2 E =
      ∑ p ∈ commonObservationPairs A B W, ∑ c ∈ C, ∑ d ∈ C,
        eventWeight (E (attachTag p.1 c, attachTag p.2 d)) (weightForBase A B C W p.1) := by
  rw [FiniteDistribution.hProb2, Finset.sum_filter]
  change (∑ x ∈ ((FiniteDistribution.uniform2 (A ×ˢ B ×ˢ C)).copyFiltration
      (fun ω => W (ω.1, ω.2.1))).supp, if E x then (taggedCopyLaw A B C W).w x else 0) = _
  rw [sumOverTaggedConditionalCopies]
  rfl

-- Project 03 · P.M48111 · lines 54–67 · adapted weighted counting on a fixed base pair
private theorem tagRowMass (C : Finset Tag) (keep : Tag → Prop) (weight : ℝ) :
    (∑ c ∈ C, ∑ _d ∈ C, eventWeight (keep c) weight) =
      ((C.filter keep).card : ℝ) * ((C.card : ℝ) * weight) := by
  calc
    _ = ∑ c ∈ C, if keep c then (C.card : ℝ) * weight else 0 := by
      refine Finset.sum_congr rfl fun c _ => ?_
      by_cases hKeep : keep c <;> simp [eventWeight, hKeep, nsmul_eq_mul]
    _ = ∑ _c ∈ C.filter keep, (C.card : ℝ) * weight :=
      (Finset.sum_filter _ _).symm
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]

private theorem halfDenseTagsGiveWeightedBound (C : Finset Tag) (keep : Tag → Prop)
    (eligible good : Prop) {weight : ℝ} (hWeight : 0 ≤ weight)
    (hHalf : good → (C.card : ℝ) ≤ 2 * (C.filter keep).card) :
    (∑ _c ∈ C, ∑ _d ∈ C, eventWeight (eligible ∧ good) weight) ≤
      2 * ∑ c ∈ C, ∑ _d ∈ C, eventWeight (eligible ∧ keep c) weight := by
  by_cases hEligible : eligible
  · simp only [hEligible, true_and]
    rw [tagRowMass C keep weight]
    by_cases hGood : good
    · simp only [eventWeight, hGood, ite_true, Finset.sum_const, nsmul_eq_mul]
      -- For each first tag the second tag still has all `C.card` choices.
      have hCommonFactor : 0 ≤ (C.card : ℝ) * weight := by positivity
      exact (mul_le_mul_of_nonneg_right (hHalf hGood) hCommonFactor).trans_eq (mul_assoc _ _ _)
    · simp only [eventWeight, hGood, ite_false, Finset.sum_const_zero]
      positivity
  · simp [eventWeight, hEligible]

-- Project 03 · P.M48111 · lines 35–67 · w628330 · adapted
/-- Restricting the first copy to admissible tags with at least half density
preserves at least half the mass of the event on good base points. -/
theorem copyProbabilityLeTwiceOfHalfDenseTags (A : Finset Ω₁) (B : Finset Ω₂) (C : Finset Tag)
    (W : Ω₁ × Ω₂ → γ) (G : Ω₁ → Ω₂ → Ω₁ → Ω₂ → Prop)
    (H : Ω₁ → Tag → Prop) (good : Ω₁ → Prop)
    (hHalf : ∀ a, good a → (C.card : ℝ) ≤ 2 * (C.filter (H a)).card) :
    ((FiniteDistribution.uniform2 (A ×ˢ B ×ˢ C)).copyFiltration
        (fun ω => W (ω.1, ω.2.1))).hProb2
        (fun x => G x.1.1 x.1.2.1 x.2.1 x.2.2.1 ∧ good x.1.1) ≤
      2 * ((FiniteDistribution.uniform2 (A ×ˢ B ×ˢ C)).copyFiltration
        (fun ω => W (ω.1, ω.2.1))).hProb2
        (fun x => G x.1.1 x.1.2.1 x.2.1 x.2.2.1 ∧ H x.1.1 x.1.2.2) := by
  change (taggedCopyLaw A B C W).hProb2 (fun x => G x.1.1 x.1.2.1 x.2.1 x.2.2.1 ∧ good x.1.1) ≤
    2 * (taggedCopyLaw A B C W).hProb2 (fun x => G x.1.1 x.1.2.1 x.2.1 x.2.2.1 ∧ H x.1.1 x.1.2.2)
  rw [taggedEventProbabilityAsRows, taggedEventProbabilityAsRows, Finset.mul_sum]
  exact Finset.sum_le_sum fun p _ =>
    halfDenseTagsGiveWeightedBound C (H p.1.1) (G p.1.1 p.1.2 p.2.1 p.2.2) (good p.1.1)
      (weightForBaseNonnegative A B C W p.1) (hHalf p.1.1)

end ErdosSzemerediTeaching
