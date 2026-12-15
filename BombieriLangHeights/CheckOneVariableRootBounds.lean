import P.Arithmetic.R.RootAbsoluteValueBounds
import BombieriLangHeights.OneVariableRootBounds
import Lean

/-!
Compare both complete types against the reading edition, and check that both
new proofs use the shared remainder argument without using that proof module.
-/

set_option smartUnfolding false in
example :
    (type_of% @OneVariableRootBounds.archimedeanBound) =
      (type_of% @ArithmeticCore.SearchHeights2.SingleCoordinateHeightBound.lead_coeff_archimedean_bound) :=
  rfl

set_option smartUnfolding false in
example :
    (type_of% @OneVariableRootBounds.nonarchimedeanBound) =
      (type_of% @ArithmeticCore.SearchHeights2.SingleCoordinateHeightBound.lead_coeff_nonarch_bound) :=
  rfl

open Lean in
set_option maxHeartbeats 4000000 in
run_cmd do
  let env ← getEnv
  let reversible := ``ArithmeticCore.SearchHeights2.SingleCoordinateHeightBound.lead_coeff_archimedean_bound
  let some reversibleModule := env.getModuleIdxFor? reversible
    | throwError "Could not locate the imported reversible proof module"

  for teaching in [``OneVariableRootBounds.archimedeanBound, ``OneVariableRootBounds.nonarchimedeanBound] do
    unless (← getConstInfo teaching).isTheorem do
      throwError "{teaching} is not a theorem"
    let some teachingModule := env.getModuleIdxFor? teaching
      | throwError "Could not locate the imported teaching module"
    let mut seen : NameSet := {}
    let mut pending : Array Name := #[teaching]
    let mut usedRemainderComparison := false
    while !pending.isEmpty do
      let name := pending.back!
      pending := pending.pop
      unless seen.contains name do
        seen := seen.insert name
        let origin := env.getModuleIdxFor? name
        if origin == some reversibleModule then
          throwError "Teaching proof depends on the reversible proof module: {name}"
        if origin == some teachingModule &&
            privateToUserName name == `OneVariableRootBounds.boundRootFromRemainder then
          usedRemainderComparison := true
        if let some info := env.find? name then
          for dependency in info.getUsedConstantsAsSet do
            unless seen.contains dependency do
              pending := pending.push dependency
    unless usedRemainderComparison do
      throwError "{teaching} did not use the shared remainder argument"

    let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
    let axioms ← collectAxioms teaching
    let extra := axioms.filter fun axiomName => !(allowed.contains axiomName)
    unless extra.isEmpty do
      throwError "Unexpected axioms in {teaching}: {extra}"
    logInfo m!"Checked {teaching}: unchanged type, isolated proof, axioms {axioms}"
