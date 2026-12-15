import P.Auxiliary.P.PrimeBlocksWithControlledLogProduct
import PrimeBlockTrimming.PrimeTrim
import Lean

universe u

set_option smartUnfolding false in
example :
    (type_of% @PrimeBlockTeaching.existsSubsetNearTarget.{u}) =
      (type_of% @AuxiliaryTheory.EffectiveMixedShimuraModelForm.PrimeBlockPartition.exists_subset_sum_between.{u}) := rfl

open Lean in
run_cmd do
  let teaching := ``PrimeBlockTeaching.existsSubsetNearTarget
  let original := ``AuxiliaryTheory.EffectiveMixedShimuraModelForm.PrimeBlockPartition.exists_subset_sum_between
  let allow : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  for d in [teaching, original] do
    let a ← collectAxioms d
    unless (a.filter fun n => !(allow.contains n)).isEmpty do
      throwError "Unexpected axioms in {d}: {a}"
  let env ← getEnv
  let mut seen : NameSet := {}
  let mut pending : Array Name := #[teaching]
  while !pending.isEmpty do
    let n := pending.back!
    pending := pending.pop
    unless seen.contains n do
      seen := seen.insert n
      if n == original then throwError "Teaching proof delegates to {n}"
      if let some info := env.find? n then
        for k in info.getUsedConstantsAsSet do
          unless seen.contains k do pending := pending.push k
  logInfo "Exact original type and standard axiom audit passed without old proof dependence."
