import P.UniformPoints.C.CutOutSetsDescentAndProjection
import UniformBombieriLang.LinearBasisDescent
import Lean

/-!
Compare the exact decoder statement, require the basis expansion and the
zero-padding argument, and reject delegation to the original proof module.
-/

set_option smartUnfolding false in
example :
    (type_of% @LinearBasisDescent.existsPaddedLinearDecoder) =
      (type_of% @UniformPoints2.ValuationDerivation.Y.exists_linear_descent_of_rank_le) := rfl

open Lean in
set_option maxHeartbeats 4000000 in
run_cmd do
  let env ← getEnv
  let teaching := ``LinearBasisDescent.existsPaddedLinearDecoder
  let reversible := ``UniformPoints2.ValuationDerivation.Y.exists_linear_descent_of_rank_le
  unless (← getConstInfo teaching).isTheorem do
    throwError "{teaching} is not a theorem"
  let some teachingModule := env.getModuleIdxFor? teaching
    | throwError "Could not locate the imported teaching module"
  let some reversibleModule := env.getModuleIdxFor? reversible
    | throwError "Could not locate the imported reversible proof module"

  let mut seen : NameSet := {}
  let mut pending : Array Name := #[teaching]
  let mut usedPadding := false
  while !pending.isEmpty do
    let name := pending.back!
    pending := pending.pop
    unless seen.contains name do
      seen := seen.insert name
      let origin := env.getModuleIdxFor? name
      if origin == some reversibleModule then
        throwError "Teaching proof delegates to the reversible proof module: {name}"
      if origin == some teachingModule &&
          privateToUserName name == `LinearBasisDescent.basisSlotsRecoverCoordinates then
        usedPadding := true
      if let some info := env.find? name then
        for dependency in info.getUsedConstantsAsSet do
          unless seen.contains dependency do
            pending := pending.push dependency
  unless usedPadding && seen.contains ``Module.Basis.sum_repr do
    throwError "Missing the padding or basis expansion argument"

  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let axioms ← collectAxioms teaching
  let extra := axioms.filter fun axiomName => !(allowed.contains axiomName)
  unless extra.isEmpty do
    throwError "Unexpected axioms in {teaching}: {extra}"
  logInfo m!"Checked {teaching}: unchanged type, isolated proof, axioms {axioms}"
