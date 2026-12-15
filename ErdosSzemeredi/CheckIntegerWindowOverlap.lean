import ErdosSzemeredi.IntegerWindowOverlap
import P.Consequences.I.IntegerWindowOverlapCount
import Lean

open ErdosSzemerediTeaching
open ArithmeticResults.SumProduct2.IntegerWindowCounting (card_filter_crossing_le)

example : (type_of% @integerWindowOverlapCardLe) = (type_of% @card_filter_crossing_le) := rfl

open Lean in
set_option maxHeartbeats 4000000 in
run_cmd do
  let env ← getEnv
  let teaching := ``integerWindowOverlapCardLe
  let reversible := ``card_filter_crossing_le
  let forbidden := `P.Consequences.I.IntegerWindowOverlapCount
  let some reversibleIdx := env.getModuleIdx? forbidden
    | throwError "Could not locate the imported reversible proof module"

  let mut modules : Array Name := #[`ErdosSzemeredi.IntegerWindowOverlap]
  let mut seenModules : NameSet := {}
  while !modules.isEmpty do
    let name := modules.back!
    modules := modules.pop
    unless seenModules.contains name do
      seenModules := seenModules.insert name
      if name == forbidden then
        throwError "The teaching import closure reaches the reversible proof module {name}"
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
      if env.getModuleIdxFor? name == some reversibleIdx then
        throwError "The teaching proof uses a reversible proof declaration: {name}"
      let some info := env.find? name
        | throwError "Missing declaration while checking proof dependencies: {name}"
      for dependency in info.getUsedConstantsAsSet do
        pending := pending.push dependency

  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  for declaration in [teaching, reversible] do
    let axioms ← collectAxioms declaration
    let unexpected := axioms.filter fun axiomName => !(allowed.contains axiomName)
    unless unexpected.isEmpty do
      throwError "Unexpected axioms in {declaration}: {unexpected}"
    logInfo m!"Checked {declaration}: axioms {axioms}"
