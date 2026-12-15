import P.Roth.S.SkolemProblemSpecifications
import Mathlib.Computability.Partrec
import Mathlib.Computability.Primrec.List

/-!
# Decide Skolem zero existence by an inclusive finite search

The inputs are a computable evaluator, a computable bound in the order and
input height, and a proof that any zero has a witness at or below that bound.
The height used here is the maximum absolute value in the input lists
(empty maximum zero). Padding the initial list with zero respects it.

The Boolean search tests index zero even when the bound is zero. Its
successor step combines the search through the preceding index with the
test at the new endpoint. Thus the finite test covers the closed window
[0, B], not the first B terms. The witness-bound hypothesis is used only
to replace unbounded existence by existence in that window.

Source: [project-03 P.M29899, lines 12–120](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-03/src/P/M29899.lean#L12-L120).
This proves conditional decidability. It neither derives a first-zero bound
nor describes the entire zero set.
-/

namespace SkolemZeroTeaching

open ArithmeticCore.Roth2.Subspace2
open Encodable

private abbrev RecurrenceLists := List ℤ × List ℤ
private abbrev BoundedSearchRequest := RecurrenceLists × ℕ

section IntegerInputHeight

-- Project 03 · P.M29899 · lines 12–17
private theorem integerMagnitudeFromCode (value : ℤ) : value.natAbs = (encode value + 1) / 2 := by
  rcases value with magnitude | magnitude
  · -- Nonnegative integers have even codes.
    change magnitude = (2 * magnitude + 1) / 2
    omega
  · -- The code of -(magnitude + 1) is odd.
    change magnitude + 1 = (2 * magnitude + 1 + 1) / 2
    omega

-- Project 03 · P.M29899 · lines 19–22
private theorem primitiveMagnitudeOfPrimitiveFunction {α : Type} [Primcodable α] {valueAt : α → ℤ}
    (valueComputable : Primrec valueAt) : Primrec fun input => (valueAt input).natAbs := by
  have magnitudeFromCode : Primrec (fun code : ℕ => (code + 1) / 2) :=
    Primrec.nat_div.comp (Primrec.succ.comp Primrec.id) (Primrec.const 2)
  exact (magnitudeFromCode.comp (Primrec.encode.comp valueComputable)).of_eq
    fun input => (integerMagnitudeFromCode (valueAt input)).symm

-- Project 03 · P.M29899 · lines 24–25
private def recurrenceAbsoluteHeight (input : RecurrenceLists) : ℕ :=
  ((input.1 ++ input.2).map Int.natAbs).foldr max 0

-- Project 03 · P.M29899 · lines 27–31
private theorem recurrenceAbsoluteHeightPrimrec : Primrec recurrenceAbsoluteHeight := by
  have inputMagnitudes : Primrec (fun input : RecurrenceLists => (input.1 ++ input.2).map Int.natAbs) :=
    Primrec.list_map (Primrec.list_append.comp Primrec.fst Primrec.snd)
      (primitiveMagnitudeOfPrimitiveFunction Primrec.snd).to₂
  have updateMaximum : Primrec₂ (fun (_ : RecurrenceLists) (step : ℕ × ℕ) => max step.1 step.2) :=
    (Primrec.nat_max.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)).to₂
  exact (Primrec.list_foldr inputMagnitudes (Primrec.const 0) updateMaximum).of_eq fun _ => rfl

-- Project 03 · P.M29899 · lines 33–41
private theorem entryMagnitudeLeListMaximum {entries : List ℤ} {value : ℤ} (isEntry : value ∈ entries) :
    value.natAbs ≤ (entries.map Int.natAbs).foldr max 0 := by
  induction entries with
  | nil => simp at isEntry
  | cons head tail tailBound =>
    rw [List.map_cons, List.foldr_cons]
    rcases List.mem_cons.mp isEntry with rfl | inTail
    · exact le_max_left _ _
    · exact (tailBound inTail).trans (le_max_right _ _)

-- Project 03 · P.M29899 · lines 43–46
private theorem absoluteEntryLeInputHeight {input : RecurrenceLists} {value : ℤ}
    (isEntry : value ∈ input.1 ++ input.2) : |value| ≤ (recurrenceAbsoluteHeight input : ℤ) := by
  rw [Int.abs_eq_natAbs]
  exact_mod_cast entryMagnitudeLeListMaximum isEntry

-- Project 03 · P.M29899 · lines 48–50
private theorem coefficientLeInputHeight (input : RecurrenceLists) (slot : Fin input.1.length) :
    |input.1.get slot| ≤ (recurrenceAbsoluteHeight input : ℤ) :=
  absoluteEntryLeInputHeight (List.mem_append_left _ (List.get_mem _ _))

-- Project 03 · P.M29899 · lines 52–58
private theorem paddedInitialValueLeInputHeight (input : RecurrenceLists) (slot : ℕ) :
    |input.2.getD slot 0| ≤ (recurrenceAbsoluteHeight input : ℤ) := by
  by_cases hasEntry : slot < input.2.length
  · rw [List.getD_eq_getElem _ _ hasEntry]
    exact absoluteEntryLeInputHeight (List.mem_append_right _ (List.getElem_mem hasEntry))
  · -- Missing initial terms are padded by zero.
    rw [List.getD_eq_default _ _ (by omega), abs_zero]
    exact Int.natCast_nonneg _

end IntegerInputHeight

section InclusiveSearch

-- Project 03 · P.M29899 · lines 60–62
private def zeroSeenThrough (input : RecurrenceLists) : ℕ → Bool
  | 0 => decide (paddedSkolemSequence input.1 input.2 0 = 0)
  | endpoint + 1 =>
    zeroSeenThrough input endpoint || decide (paddedSkolemSequence input.1 input.2 (endpoint + 1) = 0)

-- Project 03 · P.M29899 · lines 64–79
private theorem zeroSeenThroughIff (input : RecurrenceLists) (endpoint : ℕ) :
    zeroSeenThrough input endpoint = true ↔ ∃ index ≤ endpoint, paddedSkolemSequence input.1 input.2 index = 0 := by
  induction endpoint with
  | zero =>
    rw [zeroSeenThrough, decide_eq_true_iff]
    constructor
    · intro zeroAtStart
      exact ⟨0, le_rfl, zeroAtStart⟩
    · rintro ⟨index, inWindow, isZero⟩
      rwa [Nat.le_zero.mp inWindow] at isZero
  | succ previousEndpoint previousWindow =>
    rw [zeroSeenThrough, Bool.or_eq_true, previousWindow, decide_eq_true_iff]
    constructor
    · rintro (⟨index, inPreviousWindow, isZero⟩ | zeroAtNewEndpoint)
      · exact ⟨index, Nat.le_succ_of_le inPreviousWindow, isZero⟩
      · exact ⟨previousEndpoint + 1, le_rfl, zeroAtNewEndpoint⟩
    · rintro ⟨index, inWindow, isZero⟩
      rcases Nat.lt_or_eq_of_le inWindow with beforeNewEndpoint | rfl
      · exact Or.inl ⟨index, Nat.le_of_lt_succ beforeNewEndpoint, isZero⟩
      · exact Or.inr isZero

-- Project 03 · P.M29899 · lines 81–84
private theorem computableIntegerZeroTest {α : Type} [Primcodable α] {valueAt : α → ℤ}
    (evaluate : Computable valueAt) : Computable fun input => decide (valueAt input = 0) := by
  have integerEqualityTest : Primrec₂ (fun a b : ℤ => decide (a = b)) := Primrec.eq.decide
  exact (integerEqualityTest.to_comp.comp evaluate (Computable.const 0)).of_eq
    fun _ => decide_eq_decide.mpr Iff.rfl

-- Project 03 · P.M29899 · lines 86–104
private theorem computableZeroSeenThrough (evaluate : RecSeqListComputableSpec) :
    Computable fun request : BoundedSearchRequest => zeroSeenThrough request.1 request.2 := by
  let testAt : BoundedSearchRequest → Bool :=
    fun request => decide (paddedSkolemSequence request.1.1 request.1.2 request.2 = 0)
  have testComputable : Computable testAt := computableIntegerZeroTest evaluate
  let start : BoundedSearchRequest → Bool := fun request => testAt (request.1, 0)
  let extend : BoundedSearchRequest → ℕ × Bool → Bool :=
    fun request (index, found) => found || testAt (request.1, index + 1)
  have startComputable : Computable start :=
    testComputable.comp (Computable.fst.pair (Computable.const 0))
  -- The natural recursion state holds the previous endpoint and a Boolean.
  have nextRequestComputable : Computable (fun state : BoundedSearchRequest × (ℕ × Bool) =>
      (state.1.1, state.2.1 + 1)) :=
    (Computable.fst.comp Computable.fst).pair (Computable.succ.comp (Computable.fst.comp Computable.snd))
  have previousResultComputable : Computable (fun state : BoundedSearchRequest × (ℕ × Bool) => state.2.2) :=
    Computable.snd.comp Computable.snd
  have extendComputable : Computable₂ extend :=
    (Primrec.or.to_comp.comp previousResultComputable (testComputable.comp nextRequestComputable)).to₂
  refine (Computable.nat_rec Computable.snd startComputable extendComputable).of_eq ?_
  rintro ⟨input, endpoint⟩
  induction endpoint with
  | zero => rfl
  | succ previousEndpoint previousWindow =>
    rw [zeroSeenThrough.eq_2, ← previousWindow]

end InclusiveSearch

-- Project 03 · P.M29899 · lines 106–120
/-- A computable inclusive first-zero bound gives a zero-existence decision. -/
theorem decideSkolemZerosByBoundedSearch : SkolemDecidableOfBoundSpec := by
  intro evaluate bound boundComputable boundValid
  change ComputablePred (fun input : RecurrenceLists => ∃ index, paddedSkolemSequence input.1 input.2 index = 0)
  rw [ComputablePred.computable_iff]
  let endpointFor : RecurrenceLists → ℕ := fun input => bound input.1.length (recurrenceAbsoluteHeight input)
  have endpointComputable : Computable endpointFor :=
    boundComputable.comp (Computable.list_length.comp Computable.fst) recurrenceAbsoluteHeightPrimrec.to_comp
  refine ⟨fun input => zeroSeenThrough input (endpointFor input),
    (computableZeroSeenThrough evaluate).comp (Computable.id.pair endpointComputable), ?_⟩
  funext input
  apply propext
  constructor
  · intro hasZero
    have zeroInWindow := boundValid input.1.length (recurrenceAbsoluteHeight input)
      (fun slot => input.1.get slot) (fun slot => input.2.getD slot 0)
      (coefficientLeInputHeight input) (fun slot => paddedInitialValueLeInputHeight input slot) hasZero
    exact (zeroSeenThroughIff input (endpointFor input)).mpr zeroInWindow
  · intro searchSucceeded
    obtain ⟨index, _, isZero⟩ := (zeroSeenThroughIff input (endpointFor input)).mp searchSucceeded
    exact ⟨index, isZero⟩

end SkolemZeroTeaching
