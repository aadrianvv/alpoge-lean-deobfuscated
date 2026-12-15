import P.Roth.S.SkolemDecidabilityByBoundedSearch
import SkolemZero.DecideZerosByBoundedSearch
import SkolemZero.ComputePaddedRecurrenceTerms
import Lean

/-!
Compare all 13 declarations in the project-03 P.M29899 adaptation:
11 theorem types and two definition types and values.
-/

open ArithmeticCore.Roth2.Subspace2

set_option smartUnfolding false in
example : SkolemDecidableOfBoundSpec =
    (RecSeqListComputableSpec → ∀ bound : ℕ → ℕ → ℕ, Computable₂ bound →
      FirstZeroWithinBound bound → SkolemZeroExistenceDecidable) := rfl

set_option smartUnfolding false in
example (bound : ℕ → ℕ → ℕ) : FirstZeroWithinBound bound =
    (∀ (order height : ℕ) (coefficients initial : Fin order → ℤ),
      (∀ i, |coefficients i| ≤ height) → (∀ i, |initial i| ≤ height) →
        (∃ i, reverseStateRecurrenceTerm order coefficients initial i = 0) →
          ∃ i ≤ bound order height, reverseStateRecurrenceTerm order coefficients initial i = 0) := rfl

set_option smartUnfolding false in
example : SkolemZeroExistenceDecidable =
    (ComputablePred fun input : List ℤ × List ℤ =>
      ∃ index, paddedSkolemSequence input.1 input.2 index = 0) := rfl

-- The merged evaluation proof discharges exactly the recurrence input.
example (bound : ℕ → ℕ → ℕ) (boundComputable : Computable₂ bound)
    (boundValid : FirstZeroWithinBound bound) : SkolemZeroExistenceDecidable :=
  SkolemZeroTeaching.decideSkolemZerosByBoundedSearch
    SkolemZeroTeaching.computePaddedRecurrenceTerms bound boundComputable boundValid

open Lean Elab Command in
set_option maxHeartbeats 32000000 in
set_option smartUnfolding false in
run_cmd do
  let env ← getEnv
  let some originalModule := env.getModuleIdx? `P.Roth.S.SkolemDecidabilityByBoundedSearch
    | throwError "Missing the original P.M29899 reading module"
  let some teachingModule := env.getModuleIdx? `SkolemZero.DecideZerosByBoundedSearch
    | throwError "Missing the P.M29899 teaching module"
  let privateNames := env.constants.fold (init := ({} : NameMap Name)) fun mapped mangled _ =>
    if let some visible := privateToUserName? mangled then mapped.insert visible mangled else mapped
  let declarations : List (Name × Name) := [
    (`ArithmeticCore.Roth2.Subspace2.natAbs_eq_encode_succ_div_two, `SkolemZeroTeaching.integerMagnitudeFromCode),
    (`ArithmeticCore.Roth2.Subspace2.primrec_natAbs2, `SkolemZeroTeaching.primitiveMagnitudeOfPrimitiveFunction),
    (`ArithmeticCore.Roth2.Subspace2.recurrenceInputHeight, `SkolemZeroTeaching.recurrenceAbsoluteHeight),
    (`ArithmeticCore.Roth2.Subspace2.primrec_recurrence_input_height, `SkolemZeroTeaching.recurrenceAbsoluteHeightPrimrec),
    (`ArithmeticCore.Roth2.Subspace2.nat_abs_le_fold_max_of_mem, `SkolemZeroTeaching.entryMagnitudeLeListMaximum),
    (`ArithmeticCore.Roth2.Subspace2.abs_le_input_height_of_mem, `SkolemZeroTeaching.absoluteEntryLeInputHeight),
    (`ArithmeticCore.Roth2.Subspace2.abs_coeff_le_input_height, `SkolemZeroTeaching.coefficientLeInputHeight),
    (`ArithmeticCore.Roth2.Subspace2.abs_initial_le_input_height, `SkolemZeroTeaching.paddedInitialValueLeInputHeight),
    (`ArithmeticCore.Roth2.Subspace2.hasZeroThrough, `SkolemZeroTeaching.zeroSeenThrough),
    (`ArithmeticCore.Roth2.Subspace2.has_zero_through_iff, `SkolemZeroTeaching.zeroSeenThroughIff),
    (`ArithmeticCore.Roth2.Subspace2.computable_decide_int_eq_zero, `SkolemZeroTeaching.computableIntegerZeroTest),
    (`ArithmeticCore.Roth2.Subspace2.computable_has_zero_through, `SkolemZeroTeaching.computableZeroSeenThrough),
    (`ArithmeticCore.Roth2.Subspace2.skolem_decidable_of_computable_bound, `SkolemZeroTeaching.decideSkolemZerosByBoundedSearch)]
  let allowedAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let mut teachingDecls : Array Name := #[]
  for (oldVisible, newVisible) in declarations do
    let original := (privateNames.find? oldVisible).getD oldVisible
    let teaching := (privateNames.find? newVisible).getD newVisible
    unless env.getModuleIdxFor? original == some originalModule &&
        env.getModuleIdxFor? teaching == some teachingModule do
      throwError "Unexpected declaration origin: {oldVisible}, {newVisible}"
    let oldInfo ← getConstInfo original
    let newInfo ← getConstInfo teaching
    unless oldInfo.levelParams.length == newInfo.levelParams.length do
      throwError "Universe arity mismatch: {oldVisible}, {newVisible}"
    let levels := oldInfo.levelParams.map Level.param
    let sameType ← liftTermElabM do
      Lean.Meta.withTransparency .all <| Lean.Meta.isDefEq
        (oldInfo.instantiateTypeLevelParams levels) (newInfo.instantiateTypeLevelParams levels)
    unless sameType do
      throwError "Full type mismatch: {oldVisible}, {newVisible}\n{oldInfo.type}\n{newInfo.type}"
    match oldInfo, newInfo with
    | .defnInfo _, .defnInfo _ =>
      let sameValue ← liftTermElabM do
        Lean.Meta.withTransparency .all <| Lean.Meta.isDefEq
          (oldInfo.instantiateValueLevelParams! levels) (newInfo.instantiateValueLevelParams! levels)
      unless sameValue do
        throwError "Definition value mismatch: {oldVisible}, {newVisible}"
    | .thmInfo _, .thmInfo _ => pure ()
    | _, _ => throwError "Declaration kind mismatch: {oldVisible}, {newVisible}"
    let oldAxioms ← collectAxioms original
    let newAxioms ← collectAxioms teaching
    for (name, axioms) in [(oldVisible, oldAxioms), (newVisible, newAxioms)] do
      let extra := axioms.filter fun axiomName => !(allowedAxioms.contains axiomName)
      unless extra.isEmpty do
        throwError "Unexpected axioms in {name}: {extra}"
    logInfo m!"Compared {oldVisible} and {newVisible}: original axioms {oldAxioms}, teaching axioms {newAxioms}"
    teachingDecls := teachingDecls.push teaching

  -- Follow proof bodies and types, not just import declarations.
  let mut seen : NameSet := {}
  let mut pending := teachingDecls
  while !pending.isEmpty do
    let name := pending.back!
    pending := pending.pop
    unless seen.contains name do
      seen := seen.insert name
      if env.getModuleIdxFor? name == some originalModule then
        throwError "The teaching passage depends on the P.M29899 reading declaration {name}"
      let some info := env.find? name | throwError "Could not inspect dependency {name}"
      for dependency in info.getUsedConstantsAsSet do
        unless seen.contains dependency do
          pending := pending.push dependency
  logInfo "The teaching passage has no dependency on the P.M29899 reading module"

  -- With coefficients [0], a zero initial value witnesses the bound zero.
  -- With initial value [1], the first zero is exactly at the next endpoint.
  let some testDefinition := privateNames.find? `SkolemZeroTeaching.zeroSeenThrough
    | throwError "Missing the inclusive Boolean search"
  let endpointExamples : List ((List Int × List Int) × Nat × Bool) :=
    [(([0], [0]), 0, true), (([0], [1]), 0, false), (([0], [1]), 1, true)]
  for (input, endpoint, expected) in endpointExamples do
    let correct ← liftTermElabM do
      Lean.Meta.withTransparency .all <| Lean.Meta.isDefEq
        (mkApp2 (mkConst testDefinition) (toExpr input) (toExpr endpoint)) (toExpr expected)
    unless correct do
      throwError "Unexpected Boolean scan at endpoint {endpoint} for {input}"
  logInfo "The Boolean scan includes index zero and the nonzero endpoint"
