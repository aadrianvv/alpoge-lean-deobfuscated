import Lean
import Notes.ComplexFibreLimits.Proof

/-!
The stock check audits the independent late-cut proof. Its exact source
counterpart is an internal passage, not a separate Edition theorem; the
exact type comparison is done by the authenticated ephemeral replay.
-/

namespace ComplexFibreLimitsReplay
open Lean Elab Command

private def proofName (owner : ModuleIdx) (name : Name) : CommandElabM Name := do
  let env ← getEnv
  if env.getModuleIdxFor? name == some owner then return name
  let alternatives := env.constants.fold (init := (#[] : Array Name)) fun found candidate _ =>
    if privateToUserName? candidate == some name && env.getModuleIdxFor? candidate == some owner then
      found.push candidate
    else found
  let [found] := alternatives.toList | throwError "Expected exactly one teaching declaration {name}"
  return found

private def checkImports (env : Environment) (teaching retained : Name) : CommandElabM Unit := do
  let libraries : List Name := [`Init, `Lean, `Std, `Mathlib, `Batteries, `Aesop, `Qq]
  let mut seen : NameSet := {}
  let mut pending : Array Name := #[teaching]
  while !pending.isEmpty do
    let current := pending.back!
    pending := pending.pop
    unless seen.contains current do
      seen := seen.insert current
      unless libraries.any (fun n => n.isPrefixOf current) do
        unless current == teaching || current == retained do
          throwError "Unintended import in the complex-fibre proof: {current}"
        let some idx := env.getModuleIdx? current
          | throwError "Missing teaching import module {current}"
        let some data := env.header.moduleData[idx.toNat]?
          | throwError "Cannot inspect teaching import module {current}"
        for dependency in data.imports do
          unless seen.contains dependency.module do
            pending := pending.push dependency.module

set_option maxHeartbeats 16000000 in
run_cmd do
  let env ← getEnv
  let teaching := `Notes.ComplexFibreLimits.Proof
  let retained := `P.Hyperbolicity.M.MonicRootLocationBounds
  let some owner := env.getModuleIdx? teaching | throwError "Missing the separate teaching module"
  let some retainedOwner := env.getModuleIdx? retained | throwError "Missing the retained root bound"
  checkImports env teaching retained
  let endpoint ← proofName owner ``ComplexFibreLimitsTeaching.nearbyLiftFromSeparatedFibre
  let limits ← proofName owner `ComplexFibreLimitsTeaching.pointwiseLimitsOfIntegralLifts
  let point ← proofName owner `ComplexFibreLimitsTeaching.pointOfLimits
  let rootBound := ``ArithmeticCore.Hyperbolic2.ComplexPointApproximation.norm_root_le_one_add_coeff_sum2
  unless env.getModuleIdxFor? rootBound == some retainedOwner do
    throwError "Unexpected origin of the retained root bound"
  for (name, needed) in [(endpoint, [limits, point]), (limits, [rootBound])] do
    let info ← getConstInfo name
    let used := info.getUsedConstantsAsSet
    unless needed.all used.contains do
      throwError "The intended proof dependency is missing from {name}"
  let allowedAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  for declaration in [endpoint, limits, point, rootBound] do
    let axioms ← collectAxioms declaration
    unless axioms.all allowedAxioms.contains do
      throwError "Unexpected axioms in {declaration}: {axioms}"
  logInfo "The compactness and limit-map steps use the intended root bound and only standard axioms."

end ComplexFibreLimitsReplay
