import P.Roth.C.ClassificationProofPlanStatements
import Mathlib.Computability.Partrec
import Mathlib.Computability.Primrec.List

/-!
# The list algorithm produces a bounded linear recurrence

The state at time `m` is a window of consecutive terms. Reading its
`i`-th entry agrees with taking the head at time `m + i`: until that
entry reaches the head, each update shifts it one place left. The newly
appended entry is the dot product, which gives the recurrence equation.
At time zero the window is exactly the initial list, so the maximum
absolute entry of the two input lists bounds the coefficients and the
first `order` terms. The empty input needs a separate check because its
window grows from `[]` to `[0]`.

Source: Levent Alpöge, Anonymous and Claude, project-03, P.M34347.
This adapts the list-window argument and its helper lemmas, plus the
final theorem at lines 268–284. The types and list-step convention are
unchanged. The reversible reading is
`Edition/P/Roth/P/PrimitiveRecursiveListRecurrences.lean`.
The computability and interval-test lemmas earlier in P.M34347 are not
needed for this result.
-/

namespace SkolemPositivityTeaching

open ArithmeticCore.Roth2.Positivity2 ArithmeticCore.Roth2.Subspace2

-- Project 03 · P.M34347 · lines 99–106 · adapted
/-- The dot product written with zero defaults agrees with the zipped sum,
even for lists of unequal lengths. -/
private theorem zippedDotProductEqualsIndexedSum (coefficients window : List ℤ) :
    (List.zipWith (· * ·) coefficients window).sum =
      ((List.range coefficients.length).map fun i => coefficients.getI i * window.getI i).sum := by
  induction coefficients generalizing window with
  | nil => simp
  | cons coefficient coefficients previous =>
    cases window with
    | nil => simp [List.range_succ_eq_map, Function.comp_def]
    | cons entry tail => simp [List.range_succ_eq_map, previous tail, Function.comp_def]

-- Project 03 · P.M34347 · lines 121–122 · adapted
private theorem integerListHeadUsesZeroDefault (values : List ℤ) : values.headI = values.headD 0 := by
  cases values <;> rfl

section Window

variable (coefficients initial : List ℤ)

-- Project 03 · P.M34347 · lines 185–192 · adapted
private theorem nonemptyWindowLengthPreserved (initialNonempty : 0 < initial.length) (time : ℕ) :
    ((forwardDotRecurrenceStep coefficients)^[time] initial).length = initial.length := by
  induction time with
  | zero => rfl
  | succ time previous =>
    -- One entry leaves at the head and the update appends one entry.
    rw [Function.iterate_succ_apply', forwardDotRecurrenceStep, List.length_append, List.length_tail,
      previous, List.length_singleton]
    omega

-- Project 03 · P.M34347 · lines 194–213 · adapted
private theorem windowEntryEqualsFutureTerm (initialNonempty : 0 < initial.length) :
    ∀ index time, index < initial.length →
      ((forwardDotRecurrenceStep coefficients)^[time] initial).getI index =
        forwardListRecurrenceTerm coefficients initial (time + index) := by
  intro index
  induction index with
  | zero =>
    intro time _
    rw [add_zero, forwardListRecurrenceTerm, ← integerListHeadUsesZeroDefault]
    cases (forwardDotRecurrenceStep coefficients)^[time] initial <;> rfl
  | succ index earlierEntry =>
    intro time indexInBounds
    have nextWindowLength := nonemptyWindowLengthPreserved coefficients initial initialNonempty time
    have shiftTime : time + (index + 1) = time + 1 + index := by omega
    have nextEntryAgrees := earlierEntry (time + 1) (by omega)
    rw [shiftTime, ← nextEntryAgrees, Function.iterate_succ_apply', forwardDotRecurrenceStep]
    generalize (forwardDotRecurrenceStep coefficients)^[time] initial = window at nextWindowLength ⊢
    cases window with
    | nil => simp at nextWindowLength; omega
    | cons head tail =>
      -- The shifted index is still in the tail, before the appended dot product.
      simp only [List.length_cons] at nextWindowLength
      rw [List.tail_cons, List.getI_cons_succ, List.getI_append _ _ _ (by omega)]

-- Project 03 · P.M34347 · lines 215–218 · adapted
private theorem appendedEntryAtOldLength (entry : ℤ) :
    ∀ values : List ℤ, (values ++ [entry]).getI values.length = entry := by
  intro values
  induction values <;> simp_all

-- Project 03 · P.M34347 · lines 220–224 · adapted
private theorem listRangeSumEqualsFinsetSum (summand : ℕ → ℤ) (length : ℕ) :
    ((List.range length).map summand).sum = ∑ i ∈ Finset.range length, summand i := by
  induction length with
  | zero => simp
  | succ length previous => simp [List.range_succ, Finset.sum_range_succ, previous]

-- Project 03 · P.M34347 · lines 226–239 · adapted
private theorem positiveOrderWindowSatisfiesRecurrence
    (sameLength : initial.length = coefficients.length) (positiveOrder : 0 < coefficients.length) :
    IsLinearRecurrence2 (fun i : Fin coefficients.length => coefficients.get i)
      (forwardListRecurrenceTerm coefficients initial) := by
  intro time
  have initialNonempty : 0 < initial.length := sameLength ▸ positiveOrder
  have lengthAtTime := nonemptyWindowLengthPreserved coefficients initial initialNonempty time
  have appendedIndex : time + coefficients.length = time + 1 + (initial.length - 1) := by omega
  have lastIndexInBounds : initial.length - 1 < initial.length := by omega
  have lastEntryOfNextWindow := windowEntryEqualsFutureTerm coefficients initial initialNonempty
    (initial.length - 1) (time + 1) lastIndexInBounds
  -- The new recurrence term is the last entry of the next window.
  rw [appendedIndex, ← lastEntryOfNextWindow, Function.iterate_succ_apply', forwardDotRecurrenceStep]
  have tailLength : ((forwardDotRecurrenceStep coefficients)^[time] initial).tail.length =
      initial.length - 1 := by rw [List.length_tail, lengthAtTime]
  rw [← tailLength, appendedEntryAtOldLength, zippedDotProductEqualsIndexedSum,
    listRangeSumEqualsFinsetSum, ← Fin.sum_univ_eq_sum_range]
  -- The dot product uses the forward coefficient order, with window entry i
  -- equal to term time + i.
  refine Finset.sum_congr rfl ?_
  intro i _
  have windowIndexInBounds : (i : ℕ) < initial.length := by rw [sameLength]; exact i.isLt
  rw [List.getI_eq_getElem _ i.isLt,
    windowEntryEqualsFutureTerm coefficients initial initialNonempty _ _ windowIndexInBounds]
  rfl

end Window

-- Project 03 · P.M34347 · lines 241–249 · adapted
private theorem emptyInputGivesZeroTerm (time : ℕ) : forwardListRecurrenceTerm [] [] time = 0 := by
  have possibleStates (step : ℕ) :
      (forwardDotRecurrenceStep [])^[step] [] = [] ∨
        (forwardDotRecurrenceStep [])^[step] [] = [0] := by
    induction step with
    | zero => exact Or.inl rfl
    | succ step previous =>
      rw [Function.iterate_succ_apply']
      rcases previous with empty | singleton <;> simp [*, forwardDotRecurrenceStep]
  -- The head and the default for an empty list both give zero.
  rcases possibleStates time with empty | singleton <;> simp [*, forwardListRecurrenceTerm]

-- Project 03 · P.M34347 · lines 251–264 · adapted
private theorem inputAbsoluteValueLeHeight (coefficients initial : List ℤ) {value : ℤ}
    (inInput : value ∈ coefficients ++ initial) : |value| ≤ (recurrenceInputMaxAbs coefficients initial : ℤ) := by
  have entryLeFoldedMaximum (values : List ℕ) : ∀ entry ∈ values, entry ≤ values.foldr max 0 := by
    induction values with
    | nil => simp
    | cons head tail previous =>
      intro entry inList
      rw [List.foldr_cons]
      rcases List.mem_cons.mp inList with rfl | inTail
      · exact le_max_left _ _
      · exact (previous entry inTail).trans (le_max_right _ _)
  have absoluteValueInList : value.natAbs ∈ (coefficients ++ initial).map Int.natAbs :=
    List.mem_map_of_mem inInput
  rw [Int.abs_eq_natAbs]
  exact_mod_cast entryLeFoldedMaximum _ _ absoluteValueInList

-- Project 03 · P.M34347 · lines 268–284 · adapted
/-- Valid lists give the recurrence equation, the nonzero constant coefficient
and both input-height bounds needed by the residue-class theorems. -/
theorem boundedRecurrenceFromValidLists : ListRecurrenceIsRecurrence := by
  intro coefficients initial validInput
  obtain ⟨sameLength, nonzeroConstant⟩ := validInput
  have recurrence : IsLinearRecurrence2 (fun i : Fin coefficients.length => coefficients.get i)
      (forwardListRecurrenceTerm coefficients initial) := by
    rcases Nat.eq_zero_or_pos coefficients.length with zeroOrder | positiveOrder
    · have coefficientsEmpty : coefficients = [] := List.length_eq_zero_iff.mp zeroOrder
      have initialEmpty : initial = [] := List.length_eq_zero_iff.mp (sameLength.trans zeroOrder)
      subst coefficients
      subst initial
      intro time
      simp [emptyInputGivesZeroTerm]
    · exact positiveOrderWindowSatisfiesRecurrence coefficients initial sameLength positiveOrder
  refine ⟨recurrence, nonzeroConstant, ?_, ?_⟩
  · intro i
    exact inputAbsoluteValueLeHeight coefficients initial
      (List.mem_append_left _ (List.get_mem coefficients i))
  · intro i indexLtOrder
    have indexLtInitial : i < initial.length := by rw [sameLength]; exact indexLtOrder
    have initialNonempty : 0 < initial.length := by omega
    have entryIsTerm := windowEntryEqualsFutureTerm coefficients initial initialNonempty i 0 indexLtInitial
    rw [Function.iterate_zero_apply, zero_add, List.getI_eq_getElem _ indexLtInitial] at entryIsTerm
    rw [← entryIsTerm]
    exact inputAbsoluteValueLeHeight coefficients initial
      (List.mem_append_right _ (List.getElem_mem indexLtInitial))

end SkolemPositivityTeaching
