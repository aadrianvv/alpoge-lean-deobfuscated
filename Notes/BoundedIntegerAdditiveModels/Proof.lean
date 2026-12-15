import P.SpecialPoints.S.SmallIntegerModelsOfAdditiveRelations

/-!
Project-zilber-pink P.M25899:8–61. Eliminate a pivot relation if the
first vector participates in a bounded relation. Otherwise give its
integer image enough size to dominate every bounded tail sum.
-/

namespace BoundedIntegerAdditiveModelsTeaching

open Finset Function
open PureShimuraBounds2.Params (K)

variable {V : Type} [AddCommGroup V] [Module ℚ V]

-- project-zilber-pink · P.M25899 · lines 15–22 · adapted
/-- The enlarged coefficient budget still leaves room for the lifted model. -/
private theorem successorBudget (n B : ℕ) :
    (n + 1) * (B + 1) * (2 * (2 * B * B) + 2) ^ 4 ^ n ≤
      (2 * B + 2) ^ 4 ^ (n + 1) := by
  have roomForSize : n + 1 ≤ (2 * B + 2) ^ 4 ^ n :=
    (Nat.lt_pow_self (by omega)).trans (Nat.lt_pow_self (by omega))
  have roomForCoefficient : B + 1 ≤ (2 * B + 2) ^ 4 ^ n :=
    le_trans (by omega) (Nat.le_self_pow (by positivity) _)
  have squaredBase : 2 * (2 * B * B) + 2 ≤ (2 * B + 2) * (2 * B + 2) := by
    nlinarith
  have enlargedBaseBound := Nat.pow_le_pow_left squaredBase (4 ^ n)
  refine (Nat.mul_le_mul (Nat.mul_le_mul roomForSize roomForCoefficient)
    enlargedBaseBound).trans_eq ?_
  rw [mul_pow, pow_succ 4, pow_mul]
  ring

-- project-zilber-pink · P.M25899 · lines 23–24 · adapted
private theorem absProductBound {x y : ℤ} {B C : ℕ} (hx : |x| ≤ B) (hy : |y| ≤ C) :
    |x * y| ≤ (B : ℤ) * C :=
  (abs_mul _ _).trans_le (mul_le_mul hx hy (abs_nonneg _) (Nat.cast_nonneg _))

-- project-zilber-pink · P.M25899 · lines 8–50 · rel · adapted
theorem boundedRelationsHaveIntegerModel (n : ℕ) :
    ∀ (B : ℕ) (values : Fin n → V), ∃ encode : Fin n → ℤ,
      (∀ a, |encode a| ≤ ((2 * B + 2) ^ 4 ^ n : ℕ)) ∧
        ∀ z : Fin n → ℤ, (∀ a, |z a| ≤ B) →
          (∑ a, z a • values a = 0 ↔ ∑ a, z a * encode a = 0) := by
  induction n with
  | zero =>
    intro B values
    exact ⟨0, finZeroElim, fun _ _ => by simp⟩
  | succ n inductionHypothesis =>
    intro B values
    obtain ⟨tailModel, tailBound, tailExact⟩ :=
      inductionHypothesis (2 * B * B) fun a => values a.succ
    have budget := successorBudget n B
    have tailBudgetPositive :=
      Nat.one_le_pow (4 ^ n) _ (show 0 < 2 * (2 * B * B) + 2 by omega)
    generalize (2 * (2 * B * B) + 2) ^ 4 ^ n = tailCap,
      (2 * B + 2) ^ 4 ^ (n + 1) = totalCap at tailBound budget tailBudgetPositive ⊢
    have tailMassBound (y : Fin (n + 1) → ℤ) (bounded : ∀ a, |y a| ≤ B) :
        |∑ a, y a.succ * tailModel a| ≤ (n : ℤ) * ((B : ℤ) * tailCap) :=
      (abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul _ _ _ fun a _ =>
        absProductBound (bounded _) (tailBound a)).trans_eq (by simp))
    have roomForHead : (n : ℤ) * (B * tailCap) + B * tailCap + tailCap ≤ totalCap := by
      exact_mod_cast le_trans (by nlinarith [Nat.zero_le (n * tailCap)]) budget
    have headProductNonnegative : (0 : ℤ) ≤ B * tailCap := by positivity
    have tailMassNonnegative : (0 : ℤ) ≤ n * (B * tailCap) := by positivity
    simp only [Fin.sum_univ_succ]
    by_cases hasPivot : ∃ z : Fin (n + 1) → ℤ, (∀ a, |z a| ≤ B) ∧ z 0 ≠ 0 ∧
        z 0 • values 0 + ∑ a : Fin n, z a.succ • values a.succ = 0
    · obtain ⟨pivot, pivotBound, pivotNonzero, pivotRelation⟩ := hasPivot
      let encode : Fin (n + 1) → ℤ :=
        Fin.cons (-∑ a, pivot a.succ * tailModel a) fun a => pivot 0 * tailModel a
      refine ⟨encode, ?_, ?_⟩
      · intro a
        refine Fin.cases ?_ (fun i => ?_) a
        · simpa only [encode, Fin.cons_zero, abs_neg] using
            (tailMassBound pivot pivotBound).trans (show _ ≤ (totalCap : ℤ) by omega)
        · simpa only [encode, Fin.cons_succ] using
            (absProductBound (pivotBound 0) (tailBound i)).trans
              (show _ ≤ (totalCap : ℤ) by omega)
      · intro y bounded
        -- Cross-multiply to eliminate coordinate zero without dividing any integer.
        let cross (a : Fin n) := pivot 0 * y a.succ - y 0 * pivot a.succ
        have crossBound (a : Fin n) : |cross a| ≤ (2 * B * B : ℕ) :=
          (abs_sub _ _).trans
            ((add_le_add (absProductBound (pivotBound 0) (bounded _))
              (absProductBound (bounded 0) (pivotBound _))).trans_eq (by push_cast; ring))
        have vectorCross :
            (∑ a, cross a • values a.succ) =
              pivot 0 • (y 0 • values 0 + ∑ a : Fin n, y a.succ • values a.succ) := by
          calc
            _ = pivot 0 • (∑ a : Fin n, y a.succ • values a.succ) -
                  y 0 • (∑ a : Fin n, pivot a.succ • values a.succ) := by
                simp only [cross, sub_smul, mul_smul, sum_sub_distrib, ← smul_sum]
            _ = _ := by
              rw [eq_neg_of_add_eq_zero_right pivotRelation, smul_neg, sub_neg_eq_add,
                smul_comm (y 0), ← smul_add]
              exact congrArg (fun v => pivot 0 • v) (add_comm _ _)
        have integerCross :
            (∑ a, cross a * tailModel a) =
              y 0 * encode 0 + ∑ a : Fin n, y a.succ * encode a.succ := by
          calc
            _ = pivot 0 * (∑ a, y a.succ * tailModel a) -
                  y 0 * (∑ a, pivot a.succ * tailModel a) := by
                simp only [cross, sub_mul, mul_assoc, sum_sub_distrib, ← mul_sum]
            _ = _ := by
              simp only [encode, Fin.cons_zero, Fin.cons_succ, mul_neg,
                mul_left_comm _ (pivot 0), ← mul_sum]
              ring
        have exactTailTest := tailExact cross crossBound
        rw [vectorCross, integerCross, ← Int.cast_smul_eq_zsmul ℚ (pivot 0),
          smul_eq_zero_iff_right (Int.cast_ne_zero.mpr pivotNonzero)] at exactTailTest
        exact exactTailTest
    · -- Every possible bounded tail is smaller than the new head value.
      let head : ℤ := n * (B * tailCap) + 1
      let encode : Fin (n + 1) → ℤ := Fin.cons head tailModel
      refine ⟨encode, ?_, ?_⟩
      · intro a
        refine Fin.cases ?_ (fun i => ?_) a
        · change |head| ≤ (totalCap : ℤ)
          simp only [head, abs_of_nonneg (add_nonneg tailMassNonnegative zero_le_one)]
          omega
        · change |tailModel i| ≤ (totalCap : ℤ)
          exact (tailBound i).trans (by omega)
      · intro y bounded
        simp only [encode, Fin.cons_zero, Fin.cons_succ]
        by_cases headZero : y 0 = 0
        · rw [headZero, zero_smul, zero_mul, zero_add, zero_add]
          exact tailExact _ fun a =>
            (bounded _).trans (Int.ofNat_le.mpr (by nlinarith [Nat.le_mul_self B]))
        · refine iff_of_false (fun relation => hasPivot ⟨y, bounded, headZero, relation⟩) ?_
          intro encodedZero
          have mass := tailMassBound y bounded
          rw [eq_neg_of_add_eq_zero_right encodedZero, abs_neg, abs_mul,
            abs_of_nonneg (show 0 ≤ head from add_nonneg tailMassNonnegative zero_le_one)] at mass
          dsimp only [head] at mass
          nlinarith [Int.one_le_abs headZero]

-- project-zilber-pink · P.M25899 · lines 51–61 · w881442 · adapted
theorem boundedAdditiveAndEqualityModel {n : ℕ} {ι : Type} [Fintype ι]
    (cardAtMost : Fintype.card ι ≤ n) (values : ι → V) :
    ∃ encode : ι → ℤ, (∀ a, |encode a| ≤ K n) ∧
      (∀ a b d, values a + values b = values d ↔ encode a + encode b = encode d) ∧
        ∀ a b, values a = values b ↔ encode a = encode b := by
  obtain ⟨position⟩ := Embedding.nonempty_of_card_le
    (cardAtMost.trans_eq (Fintype.card_fin n).symm)
  obtain ⟨integerValues, bounded, preserves⟩ :=
    boundedRelationsHaveIntegerModel n 3 (extend position values 0)
  refine ⟨integerValues ∘ position, fun a => bounded _, ?_, ?_⟩
  · intro a b d
    -- Coefficients count occurrences, including repeated positions.
    let coefficients := fun x =>
      (if x = position a then (1 : ℤ) else 0) + (if x = position b then 1 else 0) -
        if x = position d then 1 else 0
    have thisTest := preserves coefficients (fun x => by
      dsimp only [coefficients]
      split_ifs <;> norm_num)
    simpa [coefficients, add_smul, sub_smul, add_mul, sub_mul, sum_add_distrib,
      position.injective.extend_apply, sub_eq_zero] using thisTest
  · intro a b
    let coefficients := fun x =>
      (if x = position a then (1 : ℤ) else 0) - if x = position b then 1 else 0
    have thisTest := preserves coefficients (fun x => by
      dsimp only [coefficients]
      split_ifs <;> norm_num)
    simpa [coefficients, sub_smul, sub_mul, position.injective.extend_apply, sub_eq_zero]
      using thisTest

end BoundedIntegerAdditiveModelsTeaching
