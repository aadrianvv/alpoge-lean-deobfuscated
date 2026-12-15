import P.Consequences.E.EntropySumProductStateDefinitions

/-!
# Product-event probabilities and their slices

Grouping a product event by the second coordinate expresses its weight as
a weighted sum of slice weights. For a probability distribution in the
second coordinate, this average is at most the largest slice weight.

Adapted from the Alpöge–Anonymous–Claude archive, project-03, `P.M07784` 13–45.
The distribution and product definitions come unchanged from `P.M77800`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3

namespace ErdosSzemerediTeaching

open ArithmeticResults.SumProduct2 (FiniteDistribution)
open scoped Classical

variable {Ω₁ Ω₂ : Type}

-- Project 03 · P.M07784 · lines 13–21 · w530038 · adapted
/-- Group the product event by its second coordinate and factor out that coordinate's weight. -/
theorem productEventProbabilityBySecondSlices (μ₁ : FiniteDistribution Ω₁)
    (μ₂ : FiniteDistribution Ω₂) (event : Ω₁ × Ω₂ → Prop) :
    (μ₁.abelianProd μ₂).hProb2 event =
      ∑ y ∈ μ₂.supp, μ₂.w y * μ₁.hProb2 (fun x => event (x, y)) := by
  calc
    _ = ∑ p ∈ μ₁.supp ×ˢ μ₂.supp, if event p then μ₁.w p.1 * μ₂.w p.2 else 0 := by
      change (∑ p ∈ (μ₁.supp ×ˢ μ₂.supp).filter event, μ₁.w p.1 * μ₂.w p.2) = _
      rw [Finset.sum_filter]
    _ = ∑ y ∈ μ₂.supp, ∑ x ∈ μ₁.supp, if event (x, y) then μ₁.w x * μ₂.w y else 0 := by
      rw [Finset.sum_product_right]
    _ = _ := by
      refine Finset.sum_congr rfl fun y _ => ?_
      unfold FiniteDistribution.hProb2
      rw [Finset.sum_filter, Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      by_cases hEvent : event (x, y) <;> simp [hEvent, mul_comm]

-- Project 03 · P.M07784 · lines 23–45 · w145292 · adapted
/-- A lower bound for the full event is a lower bound for some slice in the second support. -/
theorem existsSecondSliceAtLeastThreshold (μ₁ : FiniteDistribution Ω₁)
    (μ₂ : FiniteDistribution Ω₂) (h₂ : μ₂.IsProbability) (event : Ω₁ × Ω₂ → Prop) {κ : ℝ}
    (hThreshold : κ ≤ (μ₁.abelianProd μ₂).hProb2 event) :
    ∃ y ∈ μ₂.supp, κ ≤ μ₁.hProb2 (fun x => event (x, y)) := by
  have hNonempty : μ₂.supp.Nonempty := by
    by_contra hEmpty
    have hSupportEmpty := Finset.not_nonempty_iff_eq_empty.mp hEmpty
    have hMass := h₂.2
    rw [hSupportEmpty, Finset.sum_empty] at hMass
    exact zero_ne_one hMass

  let slice (y : Ω₂) : ℝ := μ₁.hProb2 (fun x => event (x, y))
  obtain ⟨largest, hLargest, hMaximum⟩ := Finset.exists_max_image μ₂.supp slice hNonempty
  have hAverageLeMaximum : (μ₁.abelianProd μ₂).hProb2 event ≤ slice largest := by
    calc
      _ = ∑ y ∈ μ₂.supp, μ₂.w y * slice y := productEventProbabilityBySecondSlices μ₁ μ₂ event
      _ ≤ ∑ y ∈ μ₂.supp, μ₂.w y * slice largest :=
        Finset.sum_le_sum fun y hy => mul_le_mul_of_nonneg_left (hMaximum y hy) (h₂.1 y)
      _ = slice largest := by
        rw [← Finset.sum_mul, h₂.2, one_mul]
  exact ⟨largest, hLargest, hThreshold.trans hAverageLeMaximum⟩

end ErdosSzemerediTeaching
