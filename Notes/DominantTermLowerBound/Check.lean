import P.Roth.S.SubspaceDominantLowerBound
import Notes.DominantTermLowerBound.Proof
import Lean

set_option smartUnfolding false in
example :
    (type_of% @SkolemPositivityTeaching.embeddedSumLowerBoundFromGeneratorField) =
    (type_of% @ArithmeticCore.Roth2.Positivity2.expSum_lower_bound_of_term) := rfl

open Lean in
run_cmd do
  let env ← getEnv
  let teaching := ``SkolemPositivityTeaching.embeddedSumLowerBoundFromGeneratorField
  let archived := ``ArithmeticCore.Roth2.Positivity2.expSum_lower_bound_of_term
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  for proof in [teaching, archived] do
    let used ← collectAxioms proof
    unless used.all (fun ax => allowed.contains ax) do
      throwError "Unexpected axioms in {proof}: {used}"
    logInfo m!"Checked {proof}: {used}"
  let terminalLibraries : List Name := [`Mathlib, `Init, `Lean, `Std, `Batteries,
    `Aesop, `Qq, `ProofWidgets, `ImportGraph, `Plausible, `LeanSearchClient, `Cli]
  let mut seen : NameSet := {}
  let mut todo : Array Name := #[teaching]
  while !todo.isEmpty do
    let name := todo.back!
    todo := todo.pop
    unless seen.contains name do
      seen := seen.insert name
      if name == archived then
        throwError "The teaching proof uses the archived target"
      if let some originIdx := env.getModuleIdxFor? name then
        if let some origin := env.allImportedModuleNames[originIdx.toNat]? then
          if terminalLibraries.any (fun root => root.isPrefixOf origin) then
            continue
      if let some info := env.find? name then
        for dependency in info.getUsedConstantsAsSet do
          unless seen.contains dependency do
            todo := todo.push dependency
  logInfo m!"The generator-field proof does not use {archived}"
