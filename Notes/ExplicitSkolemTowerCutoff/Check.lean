import Notes.ExplicitSkolemTowerCutoff.NumericEnvelope
import Lean

open ArithmeticCore.Roth2.Subspace2 SkolemTowerCutoffTeaching

/-!
The stock check uses the exact public formula and Edition cutoffs without
importing the surrounding validity proofs. The separate source projection
compares the corresponding original numeric declarations by full type.
-/

set_option smartUnfolding false in
example : (type_of% @zeroSearchCutoffLePublicFormula) =
    (∀ order height : ℕ,
      zeroSearchCutoff towerRecurrenceCoefficient cubicDegreeBound order height ≤
        SkolemProblem.Arithmetic.Roth.Subspace.skolemExplicit order height) := rfl

set_option smartUnfolding false in
example : (type_of% @zeroPeriodicityCutoffLePublicFormula) =
    (∀ order height : ℕ,
      zeroPeriodicityCutoff towerRecurrenceCoefficient cubicDegreeBound order height ≤
        SkolemProblem.Arithmetic.Roth.Subspace.skolemExplicit order height) := rfl

open Lean in
set_option maxHeartbeats 16000000 in
run_cmd do
  let root := ``zeroPeriodicityCutoffLePublicFormula
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  for decl in [``recurrenceBudgetLeFullOrder, ``discriminantBudgetLeFullOrder,
      ``internalLevelLeFullOrderCap, ``zeroSearchCutoffLePublicFormula, root] do
    let axioms ← collectAxioms decl
    unless axioms.size == allowed.length && axioms.all allowed.contains do
      throwError "Unexpected axioms in {decl}: {axioms}"
    logInfo m!"Checked {decl}: {axioms}"
  let forbidden := [`ArithmeticCore.Roth2.Subspace2.ExponentialSums.rec_bound_sum_le,
    `ArithmeticCore.Roth2.Subspace2.ExponentialSums.cube_bound_sum_le,
    `ArithmeticCore.Roth2.Subspace2.ExponentialSums.skolem_threshold_le,
    `ArithmeticCore.Roth2.Subspace2.ExponentialSums.skolem_bound_le_explicit,
    `ArithmeticCore.Roth2.Subspace2.first_zero_within_explicit_bound,
    `ArithmeticCore.Roth2.Subspace2.zeros_periodic_after_explicit_bound,
    `ArithmeticCore.Roth2.Subspace2.explicit_rec_bound_valid,
    `ArithmeticCore.Roth2.Subspace2.cube_bound_valid,
    `SkolemProblemProof.published_result]
  let required := [`SkolemTowerCutoffTeaching.rectangleSumLeFullRectangle,
    ``recurrenceBudgetLeFullOrder, ``discriminantBudgetLeFullOrder,
    ``internalLevelLeFullOrderCap, ``zeroSearchCutoffLePublicFormula]
  let env ← getEnv
  let mut seen : NameSet := {}
  let mut pending : Array Name := #[root]
  while !pending.isEmpty do
    let name := pending.back!
    pending := pending.pop
    unless seen.contains name do
      seen := seen.insert name
      if forbidden.contains name then
        throwError "Unexpected use of {name}"
      let inProject := match env.getModuleIdxFor? name with
        | none => true
        | some idx =>
          let owner := env.header.moduleNames[idx.toNat]!
          (`P.Roth).isPrefixOf owner || (`Statements).isPrefixOf owner ||
            (`Notes.ExplicitSkolemTowerCutoff).isPrefixOf owner
      if inProject then
        if let some info := env.find? name then
          for dep in info.getUsedConstantsAsSet do
            unless seen.contains dep do pending := pending.push dep
  for stage in required do
    unless seen.any (fun n => n == stage || privateToUserName? n == some stage) do
      throwError "Expected the actual proof stage {stage}"
  logInfo "Checked the shared numeric comparison for both cutoff formulas, without assuming arithmetic validity"
