import ErdosSzemeredi.IntegerEntropyFirstMoment
import P.Consequences.I.IntegerEntropyFirstMomentBound
import Lean

open ErdosSzemerediTeaching
open ArithmeticResults.SumProduct2.IntegerEntropyFirstMoment (int_entropy_le_log_first_moment)

example : (type_of% @integerEntropyLeLogFirstMoment) =
    (type_of% @int_entropy_le_log_first_moment) := rfl

open Lean in
set_option maxHeartbeats 4000000 in
run_cmd do
  let env ← getEnv
  let teaching := ``integerEntropyLeLogFirstMoment
  let reusedCrossEntropy := ``conditionalEntropyLeExpectedLogLoss
  let reversible := ``int_entropy_le_log_first_moment
  let reversibleModules : List Name :=
    [`P.Consequences.I.IntegerEntropyFirstMomentBound,
     `P.Consequences.E.EntropyLawsAndCouplingMarginals,
     `P.Consequences.C.ConditionalEntropyCrossEntropyBound]
  let forbiddenOrigins := reversibleModules.filterMap env.getModuleIdx?
  let some teachingIdx := env.getModuleIdxFor? teaching
    | throwError "Expected the imported teaching module"
  let moduleNames := env.allImportedModuleNames
  let mut modules : Array Name := #[moduleNames[teachingIdx.toNat]!]
  let mut seenModules : NameSet := {}
  while !modules.isEmpty do
    let name := modules.back!
    modules := modules.pop
    unless seenModules.contains name do
      seenModules := seenModules.insert name
      if reversibleModules.contains name then
        throwError "Teaching import closure reaches the reversible proof module {name}"
      let some idx := env.getModuleIdx? name
        | throwError "Missing teaching import in the loaded environment: {name}"
      let some data := env.header.moduleData[idx.toNat]?
        | throwError "Missing import data for {name}"
      for dependency in data.imports do
        modules := modules.push dependency.module
  let mut seen : NameSet := {}
  let mut pending : Array Name := #[teaching]
  while !pending.isEmpty do
    let name := pending.back!
    pending := pending.pop
    unless seen.contains name do
      seen := seen.insert name
      if let some origin := env.getModuleIdxFor? name then
        if forbiddenOrigins.contains origin then
          throwError "Teaching proof delegates to a reversible proof: {name}"
      let some info := env.find? name
        | throwError "Missing declaration while checking proof dependencies: {name}"
      for dependency in info.getUsedConstantsAsSet do
        pending := pending.push dependency
  unless seen.contains reusedCrossEntropy do
    throwError "The moment bound must use the teaching cross-entropy theorem"
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  for declaration in [teaching, reversible] do
    let used ← collectAxioms declaration
    let unexpected := used.filter (fun axiomName => !(allowed.contains axiomName))
    unless unexpected.isEmpty do
      throwError "Unexpected axioms in {declaration}: {unexpected}"
    logInfo m!"Checked {declaration}: axioms {used}"
