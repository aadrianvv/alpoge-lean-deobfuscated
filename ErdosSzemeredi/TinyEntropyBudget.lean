import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Absorbing the tiny-entropy charges

The one-sided estimates give separate costs for diffuse observations,
confident misses, and a cross term. This is the numerical step that
fits those costs inside the contraction budget. The tail estimates are
explicit inputs; this module does not construct or average a predictor.

Source: Alpöge, Anonymous, and Claude, project 03, `P.M79585`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3

namespace ErdosSzemerediTeaching

-- Project 03 · P.M79585 · lines 172–192 · w373111 · adapted
/-- Absorb the three contributions from the tiny-entropy score.
The `pᵢ` terms record confident misses, the `qᵢ` terms record
diffuse observations, and `Hᵢ` are the side entropies. -/
theorem tinyEntropyChargesFitBudget {ε L δ H₁ H₂ p₁ p₂ q₁ q₂ : ℝ}
    (hScale : L * ε = 7) (hL : 1 ≤ L) (hδ : 0 < δ)
    (hδOne : δ ≤ 1) (hδSquared : δ ^ 2 ≤ ε / 14) (hH₁ : 0 ≤ H₁) (hH₂ : 0 ≤ H₂)
    (hTiny : H₁ + H₂ < δ ^ 3)
    (hMiss₁ : L * p₁ ≤ H₁) (hMiss₂ : L * p₂ ≤ H₂)
    (hDiffuse₁ : δ * q₁ ≤ H₁) (hDiffuse₂ : δ * q₂ ≤ H₂)
    (hp₁ : 0 ≤ p₁) (hp₂ : 0 ≤ p₂) :
    q₁ * H₂ + H₁ * q₂ + (2 + Real.log 3) * p₁ + (2 + Real.log 3) * p₂ + 2 * H₁ * p₂ ≤
      ε * (H₁ + H₂) := by
  let S := H₁ + H₂
  have hS : 0 ≤ S := add_nonneg hH₁ hH₂
  have hSmall : S ≤ δ ^ 3 := hTiny.le
  have hε : 0 ≤ ε := by nlinarith [sq_nonneg δ]
  have hCubicLeSquare : δ ^ 3 ≤ δ ^ 2 := by
    calc
      δ ^ 3 = δ ^ 2 * δ := by ring
      _ ≤ δ ^ 2 * 1 := mul_le_mul_of_nonneg_left hδOne (sq_nonneg δ)
      _ = δ ^ 2 := mul_one _

  -- Both cross terms are controlled by the product of the two side entropies.
  have hEntropyProduct : 2 * H₁ * H₂ ≤ S * δ ^ 3 / 2 := by
    have hProductLeSquare : 2 * H₁ * H₂ ≤ S * S / 2 := by
      dsimp [S]
      nlinarith [sq_nonneg (H₁ - H₂)]
    exact hProductLeSquare.trans
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hSmall hS) two_pos.le)
  have hDiffusePair : q₁ * H₂ + H₁ * q₂ ≤ S * δ ^ 2 / 2 := by
    refine le_of_mul_le_mul_left ?_ hδ
    calc
      δ * (q₁ * H₂ + H₁ * q₂) = (δ * q₁) * H₂ + H₁ * (δ * q₂) := by ring
      _ ≤ H₁ * H₂ + H₁ * H₂ := add_le_add
        (mul_le_mul_of_nonneg_right hDiffuse₁ hH₂) (mul_le_mul_of_nonneg_left hDiffuse₂ hH₁)
      _ = 2 * H₁ * H₂ := by ring
      _ ≤ S * δ ^ 3 / 2 := hEntropyProduct
      _ = δ * (S * δ ^ 2 / 2) := by ring
  have hSecondMissLeEntropy : p₂ ≤ H₂ := by
    calc
      p₂ = 1 * p₂ := (one_mul _).symm
      _ ≤ L * p₂ := mul_le_mul_of_nonneg_right hL hp₂
      _ ≤ H₂ := hMiss₂
  have hOneCross : 2 * H₁ * p₂ ≤ S * δ ^ 2 / 2 := by
    calc
      _ ≤ 2 * H₁ * H₂ := mul_le_mul_of_nonneg_left hSecondMissLeEntropy (mul_nonneg two_pos.le hH₁)
      _ ≤ S * δ ^ 3 / 2 := hEntropyProduct
      _ ≤ S * δ ^ 2 / 2 :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hCubicLeSquare hS) two_pos.le

  -- Each confident miss was charged L. The calibration Lε = 7 converts
  -- that charge to a fraction of the allowed entropy loss.
  have hMissScaled : 7 * (p₁ + p₂) ≤ ε * S := by
    calc
      7 * (p₁ + p₂) = ε * (L * (p₁ + p₂)) := by rw [← hScale]; ring
      _ ≤ ε * S := by
        apply mul_le_mul_of_nonneg_left _ hε
        rw [mul_add]
        exact add_le_add hMiss₁ hMiss₂
  have hLogThree : Real.log 3 ≤ 2 := by
    linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 3 by norm_num)]
  have hReserve : (2 + Real.log 3) * p₁ + (2 + Real.log 3) * p₂ ≤ 4 / 7 * (ε * S) := by
    calc
      _ = (2 + Real.log 3) * (p₁ + p₂) := by ring
      _ ≤ 4 * (p₁ + p₂) := mul_le_mul_of_nonneg_right (by linarith) (add_nonneg hp₁ hp₂)
      _ ≤ 4 / 7 * (ε * S) := by linarith
  have hCrossBudget : S * δ ^ 2 ≤ ε * S / 14 := by
    calc
      _ ≤ S * (ε / 14) := mul_le_mul_of_nonneg_left hδSquared hS
      _ = ε * S / 14 := by ring

  -- The two cross costs together use at most 1/14 of εS, and the reserve
  -- costs use at most 4/7. This leaves slack in the archived bound.
  have hTotal : (q₁ * H₂ + H₁ * q₂) +
      ((2 + Real.log 3) * p₁ + (2 + Real.log 3) * p₂) + 2 * H₁ * p₂ ≤ (9 / 14) * (ε * S) := by
    linarith [hDiffusePair, hOneCross, hReserve, hCrossBudget]
  calc
    _ = (q₁ * H₂ + H₁ * q₂) + ((2 + Real.log 3) * p₁ + (2 + Real.log 3) * p₂) + 2 * H₁ * p₂ := by ring
    _ ≤ (9 / 14) * (ε * S) := hTotal
    _ ≤ ε * (H₁ + H₂) := by
      simpa only [one_mul, S] using
        mul_le_mul_of_nonneg_right (show (9 / 14 : ℝ) ≤ 1 by norm_num) (mul_nonneg hε hS)

end ErdosSzemerediTeaching
