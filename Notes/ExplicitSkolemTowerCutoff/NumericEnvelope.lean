import Statements.SkolemProblem
import P.Roth.R.RecurrenceZeroPeriodicityConstants
import P.Roth.C.CubicDegreeConstant

/-!
# Put both internal Skolem cutoffs below the public formula

At any smaller order the two coefficient sums fit into the full-order
rectangle. Bound every entry by the value at the far corner and pay
for the whole rectangle. The same full-order level cap can therefore
be used in every term of the outer order sum.

Only natural-number inequalities occur here. The fact that the chosen
tower and cubic functions are valid number-field bounds is not used.
-/

namespace SkolemTowerCutoffTeaching

open ArithmeticCore.Roth2.Subspace2
open scoped BigOperators

-- Project 03 · P.M15024 · line 36 · w425891 · public tower notation
/-- The arithmetic coefficient appearing in the public formula.
This is its value, not its arithmetic validity theorem. -/
def towerRecurrenceCoefficient (n e d : ℕ) : ℕ :=
  2 ^ 2 ^ SkolemProblem.AbcStatement.tower 4 (n + e + d + 440)

-- Project 03 · P.M74068 · lines 18–22, 65–84 · adapted
private theorem prefixSumLeLengthTimesCap {values : ℕ → ℕ} {last cap : ℕ}
    (entryBound : ∀ i ≤ last, values i ≤ cap) :
    ∑ i ∈ Finset.range (last + 1), values i ≤ (last + 1) * cap := by
  calc
    (∑ i ∈ Finset.range (last + 1), values i) ≤ ∑ i ∈ Finset.range (last + 1), cap :=
      Finset.sum_le_sum fun i hi => entryBound i (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))
    _ = (last + 1) * cap := by simp

/-- First cap every entry of the actual rectangle. Then enlarge the two
side lengths, not the summands. This works even for an order-zero input. -/
private theorem rectangleSumLeFullRectangle {values : ℕ → ℕ → ℕ}
    {rows columns fullRows fullColumns cap : ℕ}
    (rowsLe : rows ≤ fullRows) (columnsLe : columns ≤ fullColumns)
    (entryBound : ∀ i ≤ rows, ∀ j ≤ columns, values i j ≤ cap) :
    ∑ i ∈ Finset.range (rows + 1), ∑ j ∈ Finset.range (columns + 1), values i j ≤
      (fullRows + 1) * ((fullColumns + 1) * cap) := by
  calc
    _ ≤ (rows + 1) * ((columns + 1) * cap) :=
      prefixSumLeLengthTimesCap fun i hi => prefixSumLeLengthTimesCap (entryBound i hi)
    _ ≤ (fullRows + 1) * ((fullColumns + 1) * cap) :=
      Nat.mul_le_mul (Nat.succ_le_succ rowsLe)
        (Nat.mul_le_mul_right cap (Nat.succ_le_succ columnsLe))

private theorem towerMonotone (height : ℕ) : Monotone (SkolemProblem.AbcStatement.tower height) := by
  induction height with
  | zero =>
      intro a b hab
      exact hab
  | succ height ih =>
      intro a b hab
      exact Nat.pow_le_pow_right two_pos (ih hab)

-- Project 03 · P.M74068 · lines 39–42 · w084057 · adapted
theorem towerRecurrenceCoefficientMonotone {n e d n' e' d' : ℕ}
    (termsLe : n ≤ n') (degreeLe : e ≤ e') (fieldDegreeLe : d ≤ d') :
    towerRecurrenceCoefficient n e d ≤ towerRecurrenceCoefficient n' e' d' := by
  unfold towerRecurrenceCoefficient
  apply Nat.pow_le_pow_right two_pos
  apply Nat.pow_le_pow_right two_pos
  exact towerMonotone 4 (by omega)

-- Project 03 · P.M74068 · lines 65–74 · w867032 · adapted
theorem recurrenceBudgetLeFullOrder {smaller full : ℕ} (orderLe : smaller ≤ full) :
    sumConstA towerRecurrenceCoefficient smaller ≤
      (full + 1) * ((full.factorial + 1) * towerRecurrenceCoefficient full full full.factorial) := by
  unfold sumConstA
  have factorialLe := Nat.factorial_le orderLe
  exact rectangleSumLeFullRectangle orderLe factorialLe fun n hn d hd =>
    towerRecurrenceCoefficientMonotone (hn.trans orderLe) orderLe (hd.trans factorialLe)

-- Project 03 · P.M74068 · lines 76–85 · w023039 · adapted
theorem discriminantBudgetLeFullOrder {smaller full : ℕ} (orderLe : smaller ≤ full) :
    sumConstC cubicDegreeBound smaller ≤
      (full + 1) * ((full.factorial + 1) * (2 * full.factorial ^ 3)) := by
  unfold sumConstC
  have factorialLe := Nat.factorial_le orderLe
  exact rectangleSumLeFullRectangle orderLe factorialLe fun _ _ d hd =>
    Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left (hd.trans factorialLe) 3)

-- Project 03 · P.M74068 · lines 24–37 · adapted
private theorem powerMonotoneInBaseAndExponent {a b k l : ℕ}
    (basesLe : a ≤ b) (powersLe : k ≤ l) (largerBasePositive : 0 < b) : a ^ k ≤ b ^ l :=
  (Nat.pow_le_pow_left basesLe k).trans (Nat.pow_le_pow_right largerBasePositive powersLe)

private theorem selfPowerPositive (n : ℕ) : 0 < n ^ n := by
  rcases n.eq_zero_or_pos with rfl | positive
  · simp
  · exact pow_pos positive n

private theorem selfPowerMonotone {smaller full : ℕ} (orderLe : smaller ≤ full) :
    smaller ^ smaller ≤ full ^ full := by
  rcases smaller.eq_zero_or_pos with rfl | positive
  · rw [pow_zero]
    exact Nat.succ_le_of_lt (selfPowerPositive full)
  · exact powerMonotoneInBaseAndExponent orderLe orderLe (positive.trans_le orderLe)

-- Project 03 · P.M74068 · lines 44–63 · adapted
/-- Shrinking the order cannot increase its Skolem period. -/
private theorem periodMonotone {smaller full : ℕ} (orderLe : smaller ≤ full) :
    skolemResiduePeriod smaller ≤ skolemResiduePeriod full := by
  unfold skolemResiduePeriod torsionBound2
  have factorialLe := Nat.factorial_le orderLe
  exact Nat.factorial_le (powerMonotoneInBaseAndExponent
    (Nat.mul_le_mul_left 2 factorialLe) (Nat.add_le_add_right factorialLe 1)
    (Nat.mul_pos two_pos (Nat.factorial_pos full)))

private theorem coefficientCapMonotone {smaller full : ℕ} (height : ℕ) (orderLe : smaller ≤ full) :
    polyCoeffBound smaller height ≤ polyCoeffBound full height := by
  unfold polyCoeffBound
  have basesLe := Nat.mul_le_mul (selfPowerMonotone orderLe) (Nat.pow_le_pow_right (Nat.succ_pos height) orderLe)
  have positive := Nat.mul_pos (selfPowerPositive full) (pow_pos (Nat.succ_pos height) full)
  exact Nat.mul_le_mul (Nat.factorial_le orderLe)
    (powerMonotoneInBaseAndExponent basesLe orderLe positive)

private theorem expansionSizeMonotone {smaller full : ℕ} (height : ℕ) (orderLe : smaller ≤ full) :
    zeroThreshold smaller height ≤ zeroThreshold full height := by
  unfold zeroThreshold zeroSetConst
  have periodsLe := periodMonotone orderLe
  have periodPositive : 0 < 2 * skolemResiduePeriod full := Nat.mul_pos two_pos (Nat.factorial_pos _)
  have orderSquare := Nat.pow_le_pow_left orderLe 2
  have inputPowers := Nat.pow_le_pow_right (Nat.succ_pos height) periodsLe
  have periodPowers := powerMonotoneInBaseAndExponent (Nat.mul_le_mul_left 2 periodsLe)
    orderLe periodPositive
  exact Nat.mul_le_mul
    (Nat.mul_le_mul (Nat.mul_le_mul orderSquare inputPowers) periodPowers)
    (coefficientCapMonotone height orderLe)

-- Project 03 · P.M74068 · lines 12–13, 87–98 · adapted
/-- The expression named `T` in the published formula, with the
period and coefficient size taken from the full order. -/
def fullOrderLevelCap (order height : ℕ) : ℕ :=
  (order + 1) * ((order.factorial + 1) * towerRecurrenceCoefficient order order order.factorial) *
    (1 + skolemResiduePeriod order * (height + 1) + order * zeroThreshold order height +
      (order + 1) * ((order.factorial + 1) * (2 * order.factorial ^ 3)) * (height + 2)) +
    zeroThreshold order height + 1

theorem internalLevelLeFullOrderCap {smaller full : ℕ} (height : ℕ) (orderLe : smaller ≤ full) :
    levelBound towerRecurrenceCoefficient cubicDegreeBound smaller height ≤ fullOrderLevelCap full height := by
  have towerBudget := recurrenceBudgetLeFullOrder orderLe
  have cubicBudget := discriminantBudgetLeFullOrder orderLe
  have periodsLe := periodMonotone orderLe
  have sizesLe := expansionSizeMonotone height orderLe
  have levelSize :
      1 + skolemResiduePeriod smaller * (height + 1) + smaller * zeroThreshold smaller height +
          sumConstC cubicDegreeBound smaller * (height + 2) ≤
        1 + skolemResiduePeriod full * (height + 1) + full * zeroThreshold full height +
          (full + 1) * ((full.factorial + 1) * (2 * full.factorial ^ 3)) * (height + 2) := by
    exact Nat.add_le_add
      (Nat.add_le_add
        (Nat.add_le_add_left (Nat.mul_le_mul_right (height + 1) periodsLe) 1)
        (Nat.mul_le_mul orderLe sizesLe))
      (Nat.mul_le_mul_right (height + 2) cubicBudget)
  unfold levelBound fullOrderLevelCap
  exact Nat.add_le_add_right
    (Nat.add_le_add (Nat.mul_le_mul towerBudget levelSize) sizesLe) 1

/-- The outer order sum contributes (N+1) copies of the cap. The
first-zero budget adds one more period, not another order term. -/
theorem publicFormulaAsPaddedEnvelope (order height : ℕ) :
    SkolemProblem.Arithmetic.Roth.Subspace.skolemExplicit order height =
      (order + 1) * (skolemResiduePeriod order * (fullOrderLevelCap order height + 1)) +
        order + skolemResiduePeriod order := rfl

-- Project 03 · P.M74068 · lines 100–111 · w425465 · adapted
theorem zeroSearchCutoffLePublicFormula (order height : ℕ) :
    zeroSearchCutoff towerRecurrenceCoefficient cubicDegreeBound order height ≤
      SkolemProblem.Arithmetic.Roth.Subspace.skolemExplicit order height := by
  have eachOrder (smaller : ℕ) (orderLe : smaller ≤ order) :
      skolemResiduePeriod smaller * (levelBound towerRecurrenceCoefficient cubicDegreeBound smaller height + 1) ≤
        skolemResiduePeriod order * (fullOrderLevelCap order height + 1) :=
    Nat.mul_le_mul (periodMonotone orderLe)
      (Nat.add_le_add_right (internalLevelLeFullOrderCap height orderLe) 1)
  have periodCutoffBound :
      zeroPeriodicityCutoff towerRecurrenceCoefficient cubicDegreeBound order height ≤
        (order + 1) * (skolemResiduePeriod order * (fullOrderLevelCap order height + 1)) + order := by
    unfold zeroPeriodicityCutoff
    exact Nat.add_le_add_right (prefixSumLeLengthTimesCap eachOrder) order
  unfold zeroSearchCutoff
  rw [publicFormulaAsPaddedEnvelope]
  exact Nat.add_le_add_right periodCutoffBound (skolemResiduePeriod order)

-- Project 03 · P.M44661 · lines 8–11 · extracted numerical inequality
theorem zeroPeriodicityCutoffLePublicFormula (order height : ℕ) :
    zeroPeriodicityCutoff towerRecurrenceCoefficient cubicDegreeBound order height ≤
      SkolemProblem.Arithmetic.Roth.Subspace.skolemExplicit order height := by
  exact (Nat.le_add_right _ _).trans (zeroSearchCutoffLePublicFormula order height)

end SkolemTowerCutoffTeaching
