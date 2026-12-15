import P.Roth.P.PrimitiveRecursiveListRecurrences
import P.Roth.S.SkolemPeriodAndBoundComputability
import SkolemPositivity.ClassFormDecomposition
import SkolemPositivity.ListToBoundedRecurrence

/-!
# Deciding nonnegativity from finite residue-class windows

Write an original index as `L * q + r`, with `r < L`. The two bounds `K` and
`K'` concern the quotient `q`, not the original index. A bad class has both
a negative term with `K ≤ q ≤ K'` and negative terms arbitrarily far out.
The first witness makes a finite test possible. The second justifies rejecting
**ultimate** nonnegativity even though finitely many early negatives are allowed.

The Boolean functions below use only the input lists and computable bounds.
The promise on nonempty class forms enters their correctness proofs, not a
preliminary test. The tests use inclusive endpoints, as in the source.

Adapted from project-03, P.M48845 (Alpöge–Anonymous–Claude). The reversible
draft is `Edition/P/Roth/D/DecisionFromClassDichotomy.lean`. All three theorems
retain their source types. The class decomposition and list-to-recurrence proofs
come from the teaching modules. The period computation (P.M99389), height
computation and bounded Boolean check (P.M34347) still come from the reading
library. We do not import the source decision theorem.
-/

namespace SkolemPositivityTeaching

open ArithmeticCore.Roth2.Positivity2 ArithmeticCore.Roth2.Subspace2 Polynomial

-- Project 03 · P.M48845 · lines 8–40 · adapted
/-- Choose one pair of bounds before inspecting any particular residue.
The count-six estimate accepts an arbitrary starting point, whereas the
oscillating estimate requires a start beyond its own threshold. -/
theorem assembleTameClassDichotomy : TameDichotomyAssembly := by
  rintro countRestriction
    ⟨stableStart, stableStartComputable, stableNonnegative⟩
    ⟨oscillationStart, width, oscillationStartComputable, widthComputable, oscillationWitness⟩
    ⟨sixEnd, sixEndComputable, sixWitness⟩

  let classStart (order height : ℕ) := max (stableStart order height) (oscillationStart order height)
  let classEnd (order height : ℕ) :=
    max (classStart order height + width order height)
      (sixEnd (classStart order height, order, height))
  have startComputable : Computable₂ classStart :=
    Primrec.nat_max.to_comp.comp₂ stableStartComputable oscillationStartComputable
  have endComputable : Computable₂ classEnd := by
    have sixEndAtStart : Computable₂ fun order height =>
        sixEnd (classStart order height, order, height) :=
      sixEndComputable.comp (Computable.pair startComputable
        (Computable.pair Computable.fst Computable.snd))
    exact Primrec.nat_max.to_comp.comp₂
      (Primrec.nat_add.to_comp.comp₂ startComputable widthComputable) sixEndAtStart
  refine ⟨classStart, classEnd, startComputable, endComputable, ?_⟩
  intro order height coefficients sequence recurrence residue residueInRange
    size bases polynomials form nonempty tame

  rcases Classical.em (IsStableClass2 bases polynomials) with stable | notStable
  · refine Or.inl ?_
    intro q beyondStart
    exact stableNonnegative order height coefficients sequence recurrence residue residueInRange
      size bases polynomials form stable q (le_trans (le_max_left _ _) beyondStart)

  rcases Classical.em (IsOscillatingClass2 bases polynomials) with oscillating | notOscillating
  · have findNegative := oscillationWitness order height coefficients sequence recurrence
      residue residueInRange size bases polynomials form oscillating
    refine Or.inr ⟨?_, ?_⟩
    · obtain ⟨q, lower, upper, negative⟩ :=
        findNegative (classStart order height) (le_max_right _ _)
      exact ⟨q, lower, le_trans upper.le (le_max_left _ _), negative⟩
    · intro requestedStart
      obtain ⟨q, lower, _, negative⟩ :=
        findNegative (max requestedStart (oscillationStart order height)) (le_max_right _ _)
      exact ⟨q, le_trans (le_max_left _ _) lower, negative⟩

  -- Neither sign criterion applies. The count excludes ≤ 5 and = 7; the
  -- only remaining tame alternative has count six and is not critical.
  obtain ⟨atLeastSix, notSeven⟩ := countRestriction order height coefficients sequence
    recurrence residue residueInRange size bases polynomials form nonempty notStable notOscillating
  have remaining : dominantMultiplicitySum bases polynomials = 6 ∧
      ¬IsCriticalClass2 7 bases polynomials := by
    rcases tame with isStable | isOscillating | atMostFive | seven | six
    · exact (notStable isStable).elim
    · exact (notOscillating isOscillating).elim
    · exact (Nat.not_succ_le_self 5 (atLeastSix.trans atMostFive)).elim
    · exact (notSeven seven).elim
    · exact six
  have findNegative := fun start => sixWitness start order height coefficients sequence
    recurrence residue residueInRange size bases polynomials form remaining.1 remaining.2 notStable
  refine Or.inr ⟨?_, ?_⟩
  · obtain ⟨q, lower, upper, negative⟩ := findNegative (classStart order height)
    exact ⟨q, lower, le_trans upper (le_max_right _ _), negative⟩
  · intro requestedStart
    obtain ⟨q, lower, _, negative⟩ := findNegative requestedStart
    exact ⟨q, lower, negative⟩

-- Project 03 · P.M48845 · lines 42–60 · adapted
/-- Transfer the dichotomy to the list input. An empty class form represents
the zero subsequence and needs no promise about the bases or polynomials. -/
theorem listRecurrenceSignDichotomy
    {promise : (s : ℕ) → (Fin s → ℂ) → (Fin s → ℂ[X]) → Prop}
    {classStart classEnd : ℕ → ℕ → ℕ}
    (dichotomy : ClassDichotomyWith2 promise classStart classEnd)
    {coefficients initial : List ℤ} (validInput : ValidRecurrenceListInput coefficients initial)
    (promised : AllNonemptyClassesSatisfy promise coefficients.length
      (forwardListRecurrenceTerm coefficients initial))
    {residue : ℕ} (residueInRange : residue < skolemResiduePeriod coefficients.length) :
    (∀ q, classStart coefficients.length (recurrenceInputMaxAbs coefficients initial) ≤ q →
      0 ≤ forwardListRecurrenceTerm coefficients initial
        (skolemResiduePeriod coefficients.length * q + residue)) ∨
    ((∃ q, classStart coefficients.length (recurrenceInputMaxAbs coefficients initial) ≤ q ∧
      q ≤ classEnd coefficients.length (recurrenceInputMaxAbs coefficients initial) ∧
      forwardListRecurrenceTerm coefficients initial
        (skolemResiduePeriod coefficients.length * q + residue) < 0) ∧
      ∀ start, ∃ q, start ≤ q ∧ forwardListRecurrenceTerm coefficients initial
        (skolemResiduePeriod coefficients.length * q + residue) < 0) := by
  have recurrence := boundedRecurrenceFromValidLists coefficients initial validInput
  obtain ⟨size, bases, polynomials, form, _⟩ :=
    existsClassFormDecomposition _ _ _ _ recurrence residue residueInRange
  rcases Nat.eq_zero_or_pos size with rfl | nonempty
  · refine Or.inl ?_
    intro q _
    have emptySum : (forwardListRecurrenceTerm coefficients initial
        (skolemResiduePeriod coefficients.length * q + residue) : ℂ) = 0 := by
      rw [form.2.2.2 q]
      simp [exponentialPolynomialValue]
    have zeroTerm : forwardListRecurrenceTerm coefficients initial
        (skolemResiduePeriod coefficients.length * q + residue) = 0 := by
      exact_mod_cast emptySum
    exact zeroTerm.ge
  · have classPromise := promised residue residueInRange size bases polynomials form nonempty
    exact dichotomy _ _ _ _ recurrence residue residueInRange size bases polynomials
      form nonempty classPromise

-- Project 03 · P.M48845 · lines 62–147 · adapted
set_option maxHeartbeats 400000 in
/-- Build both decision procedures. We factor the shared division-with-remainder
argument into `certifyTail`: either a successful window test or eventual
nonnegativity suffices to certify every term from `L * K` onward. -/
theorem decideNonnegativityFromClassWindows : DichotomyImpliesDecision := by
  rintro promise ⟨classStart, classEnd, startComputable, endComputable, dichotomy⟩

  -- Lines 62–85: translate class indices into original indices. No hypothesis
  -- orders the two bounds, so the global test also covers the prefix up to L * K.
  let orderOf (input : List ℤ × List ℤ) := input.1.length
  let heightOf (input : List ℤ × List ℤ) := recurrenceInputMaxAbs input.1 input.2
  let periodOf (input : List ℤ × List ℤ) := skolemResiduePeriod (orderOf input)
  let firstOf (input : List ℤ × List ℤ) := classStart (orderOf input) (heightOf input)
  let lastOf (input : List ℤ × List ℤ) := classEnd (orderOf input) (heightOf input)
  let tailStart (input : List ℤ × List ℤ) := periodOf input * firstOf input
  let tailEnd (input : List ℤ × List ℤ) := periodOf input * (lastOf input + 1)
  let globalEnd (input : List ℤ × List ℤ) :=
    periodOf input * max (firstOf input) (lastOf input + 1)

  have orderComputable : Computable orderOf := Computable.list_length.comp Computable.fst
  have heightComputable : Computable heightOf := primrec_height_of.to_comp
  -- Only the period is needed from this joint result; the auxiliary functions
  -- for the other two bounds may both be zero.
  have periodComputable : Computable periodOf :=
    (computable_skolem_period_and_bounds (fun _ _ _ => 0) (fun _ _ => 0)
      (Computable.const 0) (Computable.const 0)).1.comp orderComputable
  have firstOfComputable : Computable firstOf := startComputable.comp orderComputable heightComputable
  have pastLastComputable : Computable fun input => lastOf input + 1 :=
    Primrec.nat_add.to_comp.comp (endComputable.comp orderComputable heightComputable)
      (Computable.const 1)
  have tailStartComputable : Computable tailStart :=
    Primrec.nat_mul.to_comp.comp periodComputable firstOfComputable
  have tailEndComputable : Computable tailEnd :=
    Primrec.nat_mul.to_comp.comp periodComputable pastLastComputable
  have globalEndComputable : Computable globalEnd :=
    Primrec.nat_mul.to_comp.comp periodComputable
      (Primrec.nat_max.to_comp.comp firstOfComputable pastLastComputable)
  have intervalComputable : Computable₂ fun (input : List ℤ × List ℤ) (bounds : ℕ × ℕ) =>
      checkNonnegativeInterval input bounds.1 bounds.2 :=
    primrec_check_nonnegative_interval.to_comp
  have checkWithBoundsComputable (lo hi : List ℤ × List ℤ → ℕ)
      (loComputable : Computable lo) (hiComputable : Computable hi) :
      Computable fun input => checkNonnegativeInterval input (lo input) (hi input) :=
    intervalComputable.comp Computable.id (loComputable.pair hiComputable)
  have globalTestComputable :=
    checkWithBoundsComputable (fun _ => 0) globalEnd (Computable.const 0) globalEndComputable
  have ultimateTestComputable :=
    checkWithBoundsComputable tailStart tailEnd tailStartComputable tailEndComputable

  -- Lines 92–114 and 119–147 share the same residue analysis.
  have certifyTail (coefficients initial : List ℤ)
      (validInput : ValidRecurrenceListInput coefficients initial)
      (promised : AllNonemptyClassesSatisfy promise coefficients.length
        (forwardListRecurrenceTerm coefficients initial))
      (evidence :
        (∀ m, tailStart (coefficients, initial) ≤ m → m ≤ tailEnd (coefficients, initial) →
          0 ≤ forwardListRecurrenceTerm coefficients initial m) ∨
        (∀ᶠ m in Filter.atTop, 0 ≤ forwardListRecurrenceTerm coefficients initial m)) :
      ∀ m, tailStart (coefficients, initial) ≤ m →
        0 ≤ forwardListRecurrenceTerm coefficients initial m := by
    intro m afterStart
    let period := periodOf (coefficients, initial)
    let lower := firstOf (coefficients, initial)
    let upper := lastOf (coefficients, initial)
    have periodPositive : 0 < period := Nat.factorial_pos _
    have residueInRange : m % period < period := Nat.mod_lt m periodPositive
    have quotientLarge : lower ≤ m / period :=
      (Nat.le_div_iff_mul_le periodPositive).2 (by rw [Nat.mul_comm]; exact afterStart)
    rcases listRecurrenceSignDichotomy dichotomy validInput promised residueInRange with
      nonnegative | ⟨boundedWitness, lateWitness⟩
    · have atQuotient : 0 ≤ forwardListRecurrenceTerm coefficients initial
          (period * (m / period) + m % period) := nonnegative (m / period) quotientLarge
      rwa [Nat.div_add_mod] at atQuotient
    · exfalso
      rcases evidence with passedWindow | eventuallyNonnegative
      · -- The bounded witness fits in [L * K, L * (K' + 1)] for every r < L.
        obtain ⟨q, beyondLower, belowUpper, negative⟩ := boundedWitness
        have insideLeft : period * lower ≤ period * q + m % period :=
          (Nat.mul_le_mul_left period beyondLower).trans (Nat.le_add_right _ _)
        have insideRight : period * q + m % period ≤ period * (upper + 1) := by
          calc
            period * q + m % period ≤ period * q + period :=
              Nat.add_le_add_left residueInRange.le _
            _ = period * (q + 1) := by rw [mul_add_one]
            _ ≤ period * (upper + 1) := Nat.mul_le_mul_left period (Nat.succ_le_succ belowUpper)
        exact (not_lt_of_ge (passedWindow _ insideLeft insideRight)) negative
      · -- A single early negative would not suffice here. Request a new
        -- witness beyond the eventual bound; L ≥ 1 ensures L * q + r ≥ q.
        obtain ⟨threshold, nonnegativeFrom⟩ := Filter.eventually_atTop.1 eventuallyNonnegative
        obtain ⟨q, beyondThreshold, negative⟩ := lateWitness threshold
        have late : threshold ≤ period * q + m % period :=
          (beyondThreshold.trans (Nat.le_mul_of_pos_left q periodPositive)).trans
            (Nat.le_add_right _ _)
        exact (not_lt_of_ge (nonnegativeFrom _ late)) negative

  constructor
  · -- Lines 87–114: the global test includes both the prefix and the window.
    refine ⟨_, globalTestComputable, ?_⟩
    intro coefficients initial validInput promised
    rw [check_nonnegative_interval_iff]
    refine ⟨?_, fun nonnegative m _ _ => nonnegative m⟩
    intro passed m
    rcases lt_or_ge m (tailStart (coefficients, initial)) with beforeStart | afterStart
    · have coversPrefix : tailStart (coefficients, initial) ≤ globalEnd (coefficients, initial) :=
        Nat.mul_le_mul_left _ (le_max_left _ _)
      exact passed m (Nat.zero_le _) (beforeStart.le.trans coversPrefix)
    · have coversWindow : tailEnd (coefficients, initial) ≤ globalEnd (coefficients, initial) :=
        Nat.mul_le_mul_left _ (le_max_right _ _)
      refine certifyTail coefficients initial validInput promised (Or.inl ?_) m afterStart
      intro index _ beforeEnd
      exact passed index (Nat.zero_le _) (beforeEnd.trans coversWindow)
  · -- Lines 115–147: the window alone decides ultimate nonnegativity.
    refine ⟨_, ultimateTestComputable, ?_⟩
    intro coefficients initial validInput promised
    rw [check_nonnegative_interval_iff]
    constructor
    · intro passed
      exact Filter.eventually_atTop.2 ⟨tailStart (coefficients, initial),
        certifyTail coefficients initial validInput promised (Or.inl passed)⟩
    · intro eventuallyNonnegative m afterStart _
      exact certifyTail coefficients initial validInput promised (Or.inr eventuallyNonnegative)
        m afterStart

end SkolemPositivityTeaching
