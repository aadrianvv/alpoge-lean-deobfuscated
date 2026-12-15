import P.Hyperbolicity.N.NonzeroPolynomialNearPoint
import Notes.NonzeroPolynomialNeighborhood.Proof
import Lean

open ArithmeticCore.Hyperbolic2.ComplexPointApproximation
open NonzeroPolynomialNeighborhood

set_option smartUnfolding false in
example :
    (type_of% @existsNonzeroEvaluationNear) = (type_of% @exists_near_eval_ne_zero) := rfl

namespace NonzeroPolynomialNeighborhood.Check

open Lean Elab Command

private def binderModes : Expr → List BinderInfo
  | .forallE _ _ body mode => mode :: binderModes body
  | _ => []

set_option maxHeartbeats 6000000 in
run_cmd do
  let env ← getEnv
  let old := ``exists_near_eval_ne_zero
  let new := ``existsNonzeroEvaluationNear
  let some oldModule := env.getModuleIdx? `P.Hyperbolicity.N.NonzeroPolynomialNearPoint
    | throwError "Missing the original Edition module"
  let some newModule := env.getModuleIdx? `Notes.NonzeroPolynomialNeighborhood.Proof
    | throwError "Missing the independent teaching module"
  unless env.getModuleIdxFor? old == some oldModule && env.getModuleIdxFor? new == some newModule do
    throwError "Unexpected declaration origin"
  let oldInfo ← getConstInfo old
  let newInfo ← getConstInfo new
  unless oldInfo.isTheorem && newInfo.isTheorem &&
      oldInfo.levelParams.length == newInfo.levelParams.length &&
      binderModes oldInfo.type == binderModes newInfo.type do
    throwError "Expected the same theorem and binder modes"
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  for name in [old, new] do
    let used ← collectAxioms name
    let unexpected := used.filter fun axiomName => !(allowed.contains axiomName)
    unless unexpected.isEmpty do
      throwError "Unexpected axioms in {name}: {unexpected}"

  let mut seen : NameSet := {}
  let mut reached : NameSet := {}
  let mut pending : Array Name := #[new]
  while !pending.isEmpty do
    let name := pending.back!
    pending := pending.pop
    unless seen.contains name do
      seen := seen.insert name
      let visibleName := privateToUserName name
      if (`ArithmeticCore.Hyperbolic2.ComplexPointApproximation).isPrefixOf visibleName then
        throwError "Original proof dependency used: {name}"
      reached := reached.insert visibleName
      let some info := env.find? name
        | throwError "Missing dependency: {name}"
      for dependency in info.getUsedConstantsAsSet do
        unless seen.contains dependency do
          pending := pending.push dependency
  for prerequisite in [`NonzeroPolynomialNeighborhood.neighborhoodContainsInfiniteBox,
      `NonzeroPolynomialNeighborhood.eqZeroOfVanishesOnNeighborhood,
      ``nhds_pi, ``Filter.mem_pi, ``MvPolynomial.funext_set] do
    unless reached.contains prerequisite do
      throwError "The new proof is missing its intended dependency: {prerequisite}"
  logInfo "Checked the exact neighborhood theorem, binder modes, native origins, standard axioms, and proof independence."

end NonzeroPolynomialNeighborhood.Check
