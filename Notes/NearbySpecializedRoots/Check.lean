import P.Hyperbolicity.M.MonicRootLocationBounds
import P.Hyperbolicity.N.NonzeroPolynomialNearPoint
import all Notes.NearbySpecializedRoots.Proof
import Lean

open Lean in
set_option maxHeartbeats 6000000 in
run_cmd do
  let env ← getEnv
  let endpoint := ``NearbySpecializedRoots.existsBaseAndRootNear
  let avoidance :=
    ``ArithmeticCore.Hyperbolic2.ComplexPointApproximation.exists_near_eval_ne_zero
  let nearbyRoot :=
    ``ArithmeticCore.Hyperbolic2.ComplexPointApproximation.exists_root_near_of_eval_lt_pow
  for (name, moduleName) in [(endpoint, `Notes.NearbySpecializedRoots.Proof),
      (avoidance, `P.Hyperbolicity.N.NonzeroPolynomialNearPoint),
      (nearbyRoot, `P.Hyperbolicity.M.MonicRootLocationBounds)] do
    let some owner := env.getModuleIdx? moduleName
      | throwError "Missing the expected module {moduleName}"
    unless env.getModuleIdxFor? name == some owner && (← getConstInfo name).isTheorem do
      throwError "Unexpected theorem kind or module for {name}"
  for forbiddenModule in [`P.Hyperbolicity.C.ComplexPointApproximationOffZeroLoci,
      `P.Hyperbolicity.C.ComplexLiftsThroughIntegralExtensions] do
    if (env.getModuleIdx? forbiddenModule).isSome then
      throwError "Unexpected dependency beyond the early selection: {forbiddenModule}"
  let mut seen : NameSet := {}
  let mut reached : NameSet := {}
  let mut pending : Array Name := #[endpoint]
  while !pending.isEmpty do
    let name := pending.back!
    pending := pending.pop
    unless seen.contains name do
      seen := seen.insert name
      reached := reached.insert (privateToUserName name)
      let some info := env.find? name
        | throwError "Missing dependency: {name}"
      for dependency in info.getUsedConstantsAsSet do
        unless seen.contains dependency do
          pending := pending.push dependency
  for name in [avoidance, nearbyRoot, `NearbySpecializedRoots.continuousResidual,
      ``MvPolynomial.continuous_eval, ``MvPolynomial.aeval_unique,
      ``minpoly.monic, ``minpoly.aeval] do
    unless reached.contains name do
      throwError "Missing intended proof dependency: {name}"
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let used ← collectAxioms endpoint
  unless used.all (fun name => allowed.contains name) do
    throwError "Unexpected axioms: {used}"
  logInfo m!"Checked residual continuity, minimal-polynomial specialization, the two retained leaves, and axioms {used}"
