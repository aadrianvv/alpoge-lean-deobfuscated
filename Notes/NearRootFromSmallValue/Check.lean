import P.Hyperbolicity.M.MonicRootLocationBounds
import Notes.NearRootFromSmallValue.Proof
import Lean

open ArithmeticCore.Hyperbolic2.ComplexPointApproximation
open NearRootFromSmallValue
open Polynomial

set_option smartUnfolding false in
example :
    (type_of% @existsRootNearOfSmallValue) = (type_of% @exists_root_near_of_eval_lt_pow) := rfl

namespace NearRootFromSmallValue.Check

open Lean Elab Command

private def binderModes : Expr → List BinderInfo
  | .forallE _ _ body mode => mode :: binderModes body
  | _ => []

set_option maxHeartbeats 6000000 in
run_cmd do
  let env ← getEnv
  let old := ``exists_root_near_of_eval_lt_pow
  let new := ``existsRootNearOfSmallValue
  let some oldModule := env.getModuleIdx? `P.Hyperbolicity.M.MonicRootLocationBounds
    | throwError "Missing the original Edition module"
  let some newModule := env.getModuleIdx? `Notes.NearRootFromSmallValue.Proof
    | throwError "Missing the independent teaching module"
  unless env.getModuleIdxFor? old == some oldModule && env.getModuleIdxFor? new == some newModule do
    throwError "Unexpected declaration origin"
  let oldInfo ← getConstInfo old
  let newInfo ← getConstInfo new
  unless oldInfo.isTheorem && newInfo.isTheorem &&
      oldInfo.levelParams.length == newInfo.levelParams.length &&
      binderModes oldInfo.type == binderModes newInfo.type do
    throwError "The original declaration is not matched with the same theorem and binder modes"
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
  for prerequisite in [`NearRootFromSmallValue.normEvalEqProdRootDistance,
      `NearRootFromSmallValue.radiusPowerLeNormEval,
      ``prod_multiset_X_sub_C_of_monic_of_roots_card_eq,
      ``Multiset.prod_map_le_prod_map₀] do
    unless reached.contains prerequisite do
      throwError "The new proof is missing its intended dependency: {prerequisite}"
  logInfo "Checked the exact nearby-root theorem, binder modes, native origins, standard axioms, and proof independence."

end NearRootFromSmallValue.Check
