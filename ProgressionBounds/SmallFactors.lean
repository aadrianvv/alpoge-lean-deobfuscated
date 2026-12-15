module
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Finset.Card
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.GroupWithZero.Basic
import Mathlib.Tactic.NormNum

public section

/-!
# A product budget gives enough small factors for the window argument

Charge each position `k^6` if its factor violates `r(i)^5 ≤ k^6`,
and charge it `1` otherwise. Positivity makes the charge at most
`r(i)^5` at every position. Thus the product of the charges is a
power of `k` with exponent six times the number of large factors,
and the given product bound controls that exponent.

Source: Levent Alpöge, Anonymous and Claude, project-05, P.M52053,
lines 10–32 (`w761597`) and 34–45 (`w705546`). The reversible reading is
`Edition/P/Consequences/E/ExplicitSmallFactorCount.lean`, lines 15–37
and 39–50. At P.M10450 lines 72–79, this supplies the cardinality input
for the short-window pigeonhole lemma P.M10770.
-/

namespace ProgressionBoundsTeaching

open scoped BigOperators

-- Project 05 · P.M52053 · lines 10–32 · w761597 · adapted
/-- Each large factor consumes six units of the exponent budget. -/
theorem largeFactorCountFromProductBudget {k h t : ℕ} (baseAtLeastTwo : 2 ≤ k)
    (s : Finset ℕ) (r : ℕ → ℕ) (factorsPositive : ∀ i ∈ s, 0 < r i)
    (smallBase : h ≤ k) (productBudget : ∏ i ∈ s, r i ≤ h ^ h * 4 ^ k)
    (powerBudget : 2 ^ (10 * k) ≤ k ^ t) :
    6 * (s.filter (fun i => ¬ r i ^ 5 ≤ k ^ 6)).card ≤ 5 * h + t := by
  -- Charge every index, even those which are not large.
  have chargeLe (i : ℕ) (member : i ∈ s) :
      (if ¬ r i ^ 5 ≤ k ^ 6 then k ^ 6 else 1) ≤ r i ^ 5 := by
    by_cases large : ¬ r i ^ 5 ≤ k ^ 6
    · simpa only [ite_eq_left large] using (le_of_lt (lt_of_not_ge large))
    · have powerPositive : 0 < r i ^ 5 := pow_pos (factorsPositive i member) _
      simpa only [ite_eq_right large] using Nat.succ_le_of_lt powerPositive
  have totalChargeLe :
      k ^ (6 * (s.filter (fun i => ¬ r i ^ 5 ≤ k ^ 6)).card) ≤
        (∏ i ∈ s, r i) ^ 5 := by
    calc
      _ = ∏ i ∈ s, if ¬ r i ^ 5 ≤ k ^ 6 then k ^ 6 else 1 := by
        rw [pow_mul, ← Finset.prod_filter, Finset.prod_const]
      _ ≤ ∏ i ∈ s, r i ^ 5 := Finset.prod_le_prod chargeLe
      _ = _ := Finset.prod_pow _ _ _

  have fourPower : (4 : ℕ) ^ k = 2 ^ (2 * k) := by
    rw [pow_mul]
    norm_num
  have totalBudget : (∏ i ∈ s, r i) ^ 5 ≤ k ^ (5 * h + t) := by
    calc
      _ ≤ (h ^ h * 4 ^ k) ^ 5 := Nat.pow_le_pow_left productBudget 5
      _ = h ^ (5 * h) * 2 ^ (10 * k) := by
        rw [fourPower, mul_pow, ← pow_mul, ← pow_mul]
        rw [Nat.mul_comm h 5, show 2 * k * 5 = 10 * k by omega]
      _ ≤ k ^ (5 * h) * k ^ t := Nat.mul_le_mul (Nat.pow_le_pow_left smallBase _) powerBudget
      _ = _ := (pow_add _ _ _).symm
  exact (Nat.pow_le_pow_iff_right baseAtLeastTwo).mp (totalChargeLe.trans totalBudget)

-- Project 05 · P.M52053 · lines 34–45 · w705546 · adapted
/-- At the explicit threshold, there are enough small-factor positions
to fill the cardinality premise of the later window lemma. -/
theorem manySmallFactorsOfExplicitBound {k : ℕ} (largeK : 2 ^ 100 ≤ k)
    (s : Finset ℕ) (r : ℕ → ℕ) (size : s.card = k / 2)
    (factorsPositive : ∀ i ∈ s, 0 < r i)
    (productBudget : ∏ i ∈ s, r i ≤ (k / 2) ^ (k / 2) * 4 ^ k) :
    29 * (k / 1200 + 1) < (s.filter (fun i => r i ^ 5 ≤ k ^ 6)).card := by
  have baseAtLeastTwo : 2 ≤ k := le_trans (by norm_num) largeK
  have kAtLeastTenThousand : 10000 ≤ k := le_trans (by norm_num) largeK
  have powerBudget : 2 ^ (10 * k) ≤ k ^ (k / 10 + 1) := by
    calc
      _ ≤ 2 ^ (100 * (k / 10 + 1)) := Nat.pow_le_pow_right (by norm_num) (by omega)
      _ = (2 ^ 100) ^ (k / 10 + 1) := pow_mul _ _ _
      _ ≤ _ := Nat.pow_le_pow_left largeK _
  have largeFactorBudget := largeFactorCountFromProductBudget
    baseAtLeastTwo s r factorsPositive (Nat.div_le_self k 2) productBudget powerBudget
  let small := s.filter (fun i => r i ^ 5 ≤ k ^ 6)
  have sizeSplit : small.card + (s.filter (fun i => ¬ r i ^ 5 ≤ k ^ 6)).card = k / 2 :=
    (Finset.card_filter_add_card_filter_not (s := s) (fun i => r i ^ 5 ≤ k ^ 6)).trans size
  have smallFactorDensity : k / 20 ≤ small.card := by omega
  have windowDemand : 29 * (k / 1200 + 1) < k / 20 := by omega
  exact windowDemand.trans_le smallFactorDensity

end ProgressionBoundsTeaching
