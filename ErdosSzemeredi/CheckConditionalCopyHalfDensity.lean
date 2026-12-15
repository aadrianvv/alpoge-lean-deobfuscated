import ErdosSzemeredi.ConditionalCopyHalfDensity
import P.Consequences.C.ConditionalCopyFibreCounting
import Lean

open ErdosSzemerediTeaching
open ArithmeticResults.SumProduct2.ConditionalCopyFibreCounting
  (sum_copy_support_eq_fibre_sum copy_prob_le_twice_of_half_density)

example : (type_of% @sumOverTaggedConditionalCopies) = (type_of% @sum_copy_support_eq_fibre_sum) := rfl
example : (type_of% @copyProbabilityLeTwiceOfHalfDenseTags) =
    (type_of% @copy_prob_le_twice_of_half_density) := rfl

open Lean in
set_option maxHeartbeats 4000000 in
run_cmd do
  let env ← getEnv
  let originals : List Name := [``sum_copy_support_eq_fibre_sum, ``copy_prob_le_twice_of_half_density]
  let teaching : List Name := [``sumOverTaggedConditionalCopies, ``copyProbabilityLeTwiceOfHalfDenseTags]
  let some reversibleIdx := env.getModuleIdxFor? ``copy_prob_le_twice_of_half_density
    | throwError "Could not locate the imported reversible proof module"
  let forbidden := `P.Consequences.C.ConditionalCopyFibreCounting
  let mut modules : Array Name := #[`ErdosSzemeredi.ConditionalCopyHalfDensity]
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
  let mut pending : Array Name := teaching.toArray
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
  for declaration in teaching ++ originals do
    let axioms ← collectAxioms declaration
    let unexpected := axioms.filter fun axiomName => !(allowed.contains axiomName)
    unless unexpected.isEmpty do
      throwError "Unexpected axioms in {declaration}: {unexpected}"
    logInfo m!"Checked {declaration}: axioms {axioms}"
