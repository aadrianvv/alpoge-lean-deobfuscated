import ErdosSzemeredi.ProductProbabilitySlices
import P.Consequences.P.ProductProbabilitySliceSelection
import Lean

open ErdosSzemerediTeaching
open ArithmeticResults.SumProduct2.ProductProbabilitySlices
  (prod_prob_eq_sum_second_slices exists_second_slice_prob_ge)

example : (type_of% @productEventProbabilityBySecondSlices) =
    (type_of% @prod_prob_eq_sum_second_slices) := rfl
example : (type_of% @existsSecondSliceAtLeastThreshold) =
    (type_of% @exists_second_slice_prob_ge) := rfl

open Lean in
set_option maxHeartbeats 4000000 in
run_cmd do
  let env ← getEnv
  let originals : List Name := [``prod_prob_eq_sum_second_slices, ``exists_second_slice_prob_ge]
  let teaching : List Name := [``productEventProbabilityBySecondSlices, ``existsSecondSliceAtLeastThreshold]
  let sourceModule := `P.Consequences.P.ProductProbabilitySliceSelection
  let some sourceIdx := env.getModuleIdx? sourceModule
    | throwError "Could not locate the imported reversible proof module"

  let mut modules : Array Name := #[`ErdosSzemeredi.ProductProbabilitySlices]
  let mut seenModules : NameSet := {}
  while !modules.isEmpty do
    let name := modules.back!
    modules := modules.pop
    unless seenModules.contains name do
      seenModules := seenModules.insert name
      if name == sourceModule then
        throwError "The teaching import closure reaches the reversible proof module {name}"
      let some idx := env.getModuleIdx? name
        | throwError "Missing teaching import in the loaded environment: {name}"
      let some data := env.header.moduleData[idx.toNat]?
        | throwError "Missing import data for {name}"
      for dependency in data.imports do
        modules := modules.push dependency.module

  let mut seen : NameSet := {}
  let mut pending : Array Name := teaching.toArray
  while !pending.isEmpty do
    let name := pending.back!
    pending := pending.pop
    unless seen.contains name do
      seen := seen.insert name
      if env.getModuleIdxFor? name == some sourceIdx then
        throwError "The teaching proof uses a reversible proof declaration: {name}"
      let some info := env.find? name
        | throwError "Missing declaration while checking proof dependencies: {name}"
      for dependency in info.getUsedConstantsAsSet do
        pending := pending.push dependency

  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  for declaration in teaching ++ originals do
    let axioms ← collectAxioms declaration
    let unexpected := axioms.filter fun axiomName => !(allowed.contains axiomName)
    unless unexpected.isEmpty do
      throwError "Unexpected axioms in {declaration}: {unexpected}"
    logInfo m!"Checked {declaration}: axioms {axioms}"
