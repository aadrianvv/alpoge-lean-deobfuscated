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
draft is `Edition/P/Roth/D/DecisionFromClassDichotomy.lean`. The three source
theorems retain their types. Private lemmas factor the index arithmetic
shared by the two decisions. The class decomposition and list-to-recurrence
proofs come from the teaching modules. The period computation (P.M99389), height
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

-- Project 03 · P.M48845 · lines 92–114 · adapted
-- Project 03 · P.M48845 · lines 119–147 · adapted
private def SignCasesByResidue (sequence : ℕ → ℤ) (period lower upper : ℕ) : Prop :=
  ∀ r, r < period →
    (∀ q, lower ≤ q → 0 ≤ sequence (period * q + r)) ∨
    ((∃ q, lower ≤ q ∧ q ≤ upper ∧ sequence (period * q + r) < 0) ∧
      ∀ start, ∃ q, start ≤ q ∧ sequence (period * q + r) < 0)

/-- The window and the eventual property each certify every term from
`period * lower` onward. All the arithmetic here is on abstract indices;
no estimate or computability argument is needed for this step. -/
private theorem certifyNonnegativeTail {sequence : ℕ → ℤ} {period lower upper : ℕ}
    (periodPositive : 0 < period)
    (casesByResidue : SignCasesByResidue sequence period lower upper)
    (evidence :
      (∀ m, period * lower ≤ m → m ≤ period * (upper + 1) → 0 ≤ sequence m) ∨
      (∀ᶠ m in Filter.atTop, 0 ≤ sequence m)) :
    ∀ m, period * lower ≤ m → 0 ≤ sequence m := by
  intro m afterStart
  have residueInRange : m % period < period := Nat.mod_lt m periodPositive
  have quotientLarge : lower ≤ m / period :=
    (Nat.le_div_iff_mul_le periodPositive).2 (by rw [Nat.mul_comm]; exact afterStart)
  rcases casesByResidue (m % period) residueInRange with
    nonnegative | ⟨boundedWitness, lateWitness⟩
  · have atQuotient : 0 ≤ sequence (period * (m / period) + m % period) :=
      nonnegative (m / period) quotientLarge
    rwa [Nat.div_add_mod] at atQuotient
  · exfalso
    rcases evidence with passedWindow | eventuallyNonnegative
    · -- The bounded witness fits in [period * lower, period * (upper + 1)].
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
      -- witness beyond the eventual bound; period ≥ 1 ensures period * q + r ≥ q.
      obtain ⟨threshold, nonnegativeFrom⟩ := Filter.eventually_atTop.1 eventuallyNonnegative
      obtain ⟨q, beyondThreshold, negative⟩ := lateWitness threshold
      have late : threshold ≤ period * q + m % period :=
        (beyondThreshold.trans (Nat.le_mul_of_pos_left q periodPositive)).trans
          (Nat.le_add_right _ _)
      exact (not_lt_of_ge (nonnegativeFrom _ late)) negative

-- Project 03 · P.M48845 · lines 87–147 · adapted
/-- The two index-range characterizations, independent of how the bounds are computed. -/
private theorem windowCriteria {sequence : ℕ → ℤ} {period lower upper : ℕ}
    (periodPositive : 0 < period)
    (casesByResidue : SignCasesByResidue sequence period lower upper) :
    ((∀ m, 0 ≤ m → m ≤ period * max lower (upper + 1) → 0 ≤ sequence m) ↔
      ∀ m, 0 ≤ sequence m) ∧
    ((∀ m, period * lower ≤ m → m ≤ period * (upper + 1) → 0 ≤ sequence m) ↔
      ∀ᶠ m in Filter.atTop, 0 ≤ sequence m) := by
  have certifyTail := certifyNonnegativeTail periodPositive casesByResidue
  constructor
  · -- The global window covers both the prefix and every possible bounded witness.
    refine ⟨?_, fun nonnegative m _ _ => nonnegative m⟩
    intro passed m
    rcases lt_or_ge m (period * lower) with beforeStart | afterStart
    · have coversPrefix : period * lower ≤ period * max lower (upper + 1) :=
        Nat.mul_le_mul_left period (le_max_left lower (upper + 1))
      exact passed m (Nat.zero_le _) (beforeStart.le.trans coversPrefix)
    · have coversWindow : period * (upper + 1) ≤ period * max lower (upper + 1) :=
        Nat.mul_le_mul_left period (le_max_right lower (upper + 1))
      have window : ∀ n, period * lower ≤ n → n ≤ period * (upper + 1) → 0 ≤ sequence n :=
        fun n _ beforeEnd => passed n (Nat.zero_le _) (beforeEnd.trans coversWindow)
      exact certifyTail (Or.inl window) m afterStart
  · -- The ultimate test needs only the witness window, not the prefix.
    constructor
    · intro passed
      exact Filter.eventually_atTop.2 ⟨period * lower, certifyTail (Or.inl passed)⟩
    · intro eventuallyNonnegative m afterStart _
      exact certifyTail (Or.inr eventuallyNonnegative) m afterStart

-- Project 03 · P.M48845 · lines 62–85 · adapted
private abbrev DecisionInput := List ℤ × List ℤ

private def decisionOrder (input : DecisionInput) : ℕ := input.1.length

private def decisionHeight (input : DecisionInput) : ℕ :=
  recurrenceInputMaxAbs input.1 input.2

private def decisionPeriod (input : DecisionInput) : ℕ :=
  skolemResiduePeriod (decisionOrder input)

private def classCutoffOf (cutoff : ℕ → ℕ → ℕ) (input : DecisionInput) : ℕ :=
  cutoff (decisionOrder input) (decisionHeight input)

private def pastClassCutoffOf (cutoff : ℕ → ℕ → ℕ) (input : DecisionInput) : ℕ :=
  classCutoffOf cutoff input + 1

private def tailWindowStart (classStart : ℕ → ℕ → ℕ) (input : DecisionInput) : ℕ :=
  decisionPeriod input * classCutoffOf classStart input

private def tailWindowEnd (classEnd : ℕ → ℕ → ℕ) (input : DecisionInput) : ℕ :=
  decisionPeriod input * pastClassCutoffOf classEnd input

-- Do not assume the class cutoffs are ordered. The global search must also
-- cover the prefix that ends at the lower cutoff.
private def globalWindowEnd (classStart classEnd : ℕ → ℕ → ℕ) (input : DecisionInput) : ℕ :=
  decisionPeriod input * max (classCutoffOf classStart input) (pastClassCutoffOf classEnd input)

private theorem computableDecisionOrder : Computable decisionOrder := by
  change Computable (fun input : DecisionInput => input.1.length)
  exact Computable.list_length.comp Computable.fst

private theorem computableDecisionHeight : Computable decisionHeight := by
  change Computable (fun input : DecisionInput => recurrenceInputMaxAbs input.1 input.2)
  exact primrec_height_of.to_comp

private theorem computableDecisionPeriod : Computable decisionPeriod := by
  -- We need only the period from this joint result, so the two other
  -- functions used to form zero bounds may both be zero.
  have periodComputable : Computable skolemResiduePeriod :=
    (computable_skolem_period_and_bounds (fun _ _ _ => 0) (fun _ _ => 0)
      (Computable.const 0) (Computable.const 0)).1
  change Computable (fun input : DecisionInput => skolemResiduePeriod (decisionOrder input))
  exact periodComputable.comp computableDecisionOrder

private theorem computableClassCutoffOf {cutoff : ℕ → ℕ → ℕ}
    (cutoffComputable : Computable₂ cutoff) : Computable (classCutoffOf cutoff) := by
  change Computable (fun input : DecisionInput => cutoff (decisionOrder input) (decisionHeight input))
  exact cutoffComputable.comp computableDecisionOrder computableDecisionHeight

private theorem computablePastClassCutoffOf {cutoff : ℕ → ℕ → ℕ}
    (cutoffComputable : Computable₂ cutoff) : Computable (pastClassCutoffOf cutoff) := by
  change Computable (fun input : DecisionInput => classCutoffOf cutoff input + 1)
  exact Primrec.nat_add.to_comp.comp (computableClassCutoffOf cutoffComputable)
    (Computable.const 1)

private theorem computableTailWindowStart {classStart : ℕ → ℕ → ℕ}
    (startComputable : Computable₂ classStart) : Computable (tailWindowStart classStart) := by
  change Computable (fun input : DecisionInput => decisionPeriod input * classCutoffOf classStart input)
  exact Primrec.nat_mul.to_comp.comp computableDecisionPeriod
    (computableClassCutoffOf startComputable)

private theorem computableTailWindowEnd {classEnd : ℕ → ℕ → ℕ}
    (endComputable : Computable₂ classEnd) : Computable (tailWindowEnd classEnd) := by
  change Computable (fun input : DecisionInput => decisionPeriod input * pastClassCutoffOf classEnd input)
  exact Primrec.nat_mul.to_comp.comp computableDecisionPeriod
    (computablePastClassCutoffOf endComputable)

private theorem computableGlobalWindowEnd {classStart classEnd : ℕ → ℕ → ℕ}
    (startComputable : Computable₂ classStart) (endComputable : Computable₂ classEnd) :
    Computable (globalWindowEnd classStart classEnd) := by
  change Computable (fun input : DecisionInput =>
    decisionPeriod input * max (classCutoffOf classStart input) (pastClassCutoffOf classEnd input))
  exact Primrec.nat_mul.to_comp.comp computableDecisionPeriod
    (Primrec.nat_max.to_comp.comp (computableClassCutoffOf startComputable)
      (computablePastClassCutoffOf endComputable))

-- Compose on the checker's actual, unary input type. Keeping the checker
-- abstract here avoids expanding the interval loop while building its input.
private theorem computablePairedCheck
    (evaluate : DecisionInput × (ℕ × ℕ) → Bool) (evaluateComputable : Computable evaluate)
    {lo hi : DecisionInput → ℕ} (loComputable : Computable lo) (hiComputable : Computable hi) :
    Computable (fun input : DecisionInput => evaluate (input, (lo input, hi input))) := by
  have boundsComputable : Computable (fun input : DecisionInput => (lo input, hi input)) :=
    Computable.pair (f := lo) (g := hi) loComputable hiComputable
  have queryComputable : Computable (fun input : DecisionInput => (input, (lo input, hi input))) :=
    Computable.pair (f := (id : DecisionInput → DecisionInput))
      (g := fun input : DecisionInput => (lo input, hi input)) Computable.id boundsComputable
  exact Computable.comp (f := evaluate) (g := fun input => (input, (lo input, hi input)))
    evaluateComputable queryComputable

private theorem computableWindowCheck {lo hi : DecisionInput → ℕ}
    (loComputable : Computable lo) (hiComputable : Computable hi) :
    Computable (fun input => checkNonnegativeInterval input (lo input) (hi input)) :=
  computablePairedCheck
    (fun query : DecisionInput × (ℕ × ℕ) => checkNonnegativeInterval query.1 query.2.1 query.2.2)
    (Primrec.to_comp primrec_check_nonnegative_interval) loComputable hiComputable

-- Project 03 · P.M48845 · lines 87–147 · adapted
private def globalWindowTest (classStart classEnd : ℕ → ℕ → ℕ) (input : DecisionInput) : Bool :=
  checkNonnegativeInterval input 0 (globalWindowEnd classStart classEnd input)

private def ultimateWindowTest (classStart classEnd : ℕ → ℕ → ℕ) (input : DecisionInput) : Bool :=
  checkNonnegativeInterval input (tailWindowStart classStart input) (tailWindowEnd classEnd input)

private theorem computableGlobalWindowTest {classStart classEnd : ℕ → ℕ → ℕ}
    (startComputable : Computable₂ classStart) (endComputable : Computable₂ classEnd) :
    Computable (globalWindowTest classStart classEnd) := by
  change Computable (fun input : DecisionInput =>
    checkNonnegativeInterval input 0 (globalWindowEnd classStart classEnd input))
  exact computableWindowCheck (lo := fun _ => 0)
    (Computable.const 0) (computableGlobalWindowEnd startComputable endComputable)

private theorem computableUltimateWindowTest {classStart classEnd : ℕ → ℕ → ℕ}
    (startComputable : Computable₂ classStart) (endComputable : Computable₂ classEnd) :
    Computable (ultimateWindowTest classStart classEnd) := by
  change Computable (fun input : DecisionInput =>
    checkNonnegativeInterval input (tailWindowStart classStart input) (tailWindowEnd classEnd input))
  exact computableWindowCheck (computableTailWindowStart startComputable)
    (computableTailWindowEnd endComputable)

private theorem listWindowCriteria
    {promise : (s : ℕ) → (Fin s → ℂ) → (Fin s → ℂ[X]) → Prop}
    {classStart classEnd : ℕ → ℕ → ℕ} (dichotomy : ClassDichotomyWith2 promise classStart classEnd)
    {coefficients initial : List ℤ} (validInput : ValidRecurrenceListInput coefficients initial)
    (promised : AllNonemptyClassesSatisfy promise coefficients.length
      (forwardListRecurrenceTerm coefficients initial)) :
    ((∀ m, 0 ≤ m → m ≤ globalWindowEnd classStart classEnd (coefficients, initial) →
      0 ≤ forwardListRecurrenceTerm coefficients initial m) ↔
      ∀ m, 0 ≤ forwardListRecurrenceTerm coefficients initial m) ∧
    ((∀ m, tailWindowStart classStart (coefficients, initial) ≤ m →
      m ≤ tailWindowEnd classEnd (coefficients, initial) →
      0 ≤ forwardListRecurrenceTerm coefficients initial m) ↔
      ∀ᶠ m in Filter.atTop, 0 ≤ forwardListRecurrenceTerm coefficients initial m) := by
  have periodPositive : 0 < decisionPeriod (coefficients, initial) := Nat.factorial_pos _
  have residueCases : SignCasesByResidue (forwardListRecurrenceTerm coefficients initial)
      (decisionPeriod (coefficients, initial)) (classCutoffOf classStart (coefficients, initial))
      (classCutoffOf classEnd (coefficients, initial)) := by
    intro residue residueInRange
    exact listRecurrenceSignDichotomy dichotomy validInput promised residueInRange
  exact windowCriteria periodPositive residueCases

private theorem globalWindowTestCorrect
    {promise : (s : ℕ) → (Fin s → ℂ) → (Fin s → ℂ[X]) → Prop}
    {classStart classEnd : ℕ → ℕ → ℕ} (dichotomy : ClassDichotomyWith2 promise classStart classEnd)
    (coefficients initial : List ℤ) (validInput : ValidRecurrenceListInput coefficients initial)
    (promised : AllNonemptyClassesSatisfy promise coefficients.length
      (forwardListRecurrenceTerm coefficients initial)) :
    globalWindowTest classStart classEnd (coefficients, initial) = true ↔
      ∀ m, 0 ≤ forwardListRecurrenceTerm coefficients initial m :=
  (check_nonnegative_interval_iff (coefficients, initial) 0
    (globalWindowEnd classStart classEnd (coefficients, initial))).trans
      (listWindowCriteria dichotomy validInput promised).1

private theorem ultimateWindowTestCorrect
    {promise : (s : ℕ) → (Fin s → ℂ) → (Fin s → ℂ[X]) → Prop}
    {classStart classEnd : ℕ → ℕ → ℕ} (dichotomy : ClassDichotomyWith2 promise classStart classEnd)
    (coefficients initial : List ℤ) (validInput : ValidRecurrenceListInput coefficients initial)
    (promised : AllNonemptyClassesSatisfy promise coefficients.length
      (forwardListRecurrenceTerm coefficients initial)) :
    ultimateWindowTest classStart classEnd (coefficients, initial) = true ↔
      ∀ᶠ m in Filter.atTop, 0 ≤ forwardListRecurrenceTerm coefficients initial m :=
  (check_nonnegative_interval_iff (coefficients, initial)
    (tailWindowStart classStart (coefficients, initial))
    (tailWindowEnd classEnd (coefficients, initial))).trans
      (listWindowCriteria dichotomy validInput promised).2

private theorem globalDecisionFromWindow
    {promise : (s : ℕ) → (Fin s → ℂ) → (Fin s → ℂ[X]) → Prop}
    {classStart classEnd : ℕ → ℕ → ℕ}
    (startComputable : Computable₂ classStart) (endComputable : Computable₂ classEnd)
    (dichotomy : ClassDichotomyWith2 promise classStart classEnd) : PositivityDecisionOn2 promise :=
  ⟨globalWindowTest classStart classEnd, computableGlobalWindowTest startComputable endComputable,
    globalWindowTestCorrect dichotomy⟩

private theorem ultimateDecisionFromWindow
    {promise : (s : ℕ) → (Fin s → ℂ) → (Fin s → ℂ[X]) → Prop}
    {classStart classEnd : ℕ → ℕ → ℕ}
    (startComputable : Computable₂ classStart) (endComputable : Computable₂ classEnd)
    (dichotomy : ClassDichotomyWith2 promise classStart classEnd) :
    UltimatePositivityDecisionOn2 promise :=
  ⟨ultimateWindowTest classStart classEnd,
    computableUltimateWindowTest startComputable endComputable, ultimateWindowTestCorrect dichotomy⟩

-- Project 03 · P.M48845 · lines 62–147 · adapted
/-- Package the two computable checks with their distinct correctness guarantees. -/
theorem decideNonnegativityFromClassWindows : DichotomyImpliesDecision := by
  rintro promise ⟨classStart, classEnd, startComputable, endComputable, dichotomy⟩
  exact And.intro (globalDecisionFromWindow startComputable endComputable dichotomy)
    (ultimateDecisionFromWindow startComputable endComputable dichotomy)

end SkolemPositivityTeaching
