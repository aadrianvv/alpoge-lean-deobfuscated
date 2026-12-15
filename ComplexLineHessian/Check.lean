import P.Hypersurfaces.C.ComplexLineHessianEstimates
import ComplexLineHessian.TwoDirections
import Lean

/-!
Compare the exact theorem type and require the independent one-direction
and cubic-remainder arguments.
-/

set_option smartUnfolding false in
example :
    (type_of% @ComplexLineHessian.quadraticGrowthLeHessianTrace) =
      (type_of% @SmoothHypersurfaces2.ComplexLineHessianBounds.low) := rfl

open Lean in
set_option maxHeartbeats 4000000 in
run_cmd do
  let env ← getEnv
  let teaching := ``ComplexLineHessian.quadraticGrowthLeHessianTrace
  let reversible := ``SmoothHypersurfaces2.ComplexLineHessianBounds.low
  unless (← getConstInfo teaching).isTheorem do
    throwError "{teaching} is not a theorem"
  let some teachingModule := env.getModuleIdxFor? teaching
    | throwError "Could not locate the imported teaching module"
  let some reversibleModule := env.getModuleIdxFor? reversible
    | throwError "Could not locate the imported reversible proof module"

  let mut seen : NameSet := {}
  let mut pending : Array Name := #[teaching]
  let mut usedOneDirection := false
  let mut usedCubicRemainder := false
  while !pending.isEmpty do
    let name := pending.back!
    pending := pending.pop
    unless seen.contains name do
      seen := seen.insert name
      let origin := env.getModuleIdxFor? name
      if origin == some reversibleModule then
        throwError "Teaching proof delegates to the reversible proof module: {name}"
      if origin == some teachingModule then
        if privateToUserName name == `ComplexLineHessian.compareOneDirection then
          usedOneDirection := true
        if privateToUserName name == `ComplexLineHessian.dropCubicRemainder then
          usedCubicRemainder := true
      if let some info := env.find? name then
        for dependency in info.getUsedConstantsAsSet do
          unless seen.contains dependency do
            pending := pending.push dependency
  unless usedOneDirection && usedCubicRemainder do
    throwError "Missing the one-direction argument or the cubic-remainder comparison"

  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let axioms ← collectAxioms teaching
  let extra := axioms.filter fun axiomName => !(allowed.contains axiomName)
  unless extra.isEmpty do
    throwError "Unexpected axioms in {teaching}: {extra}"
  logInfo m!"Checked {teaching}: unchanged type, isolated proof, axioms {axioms}"
