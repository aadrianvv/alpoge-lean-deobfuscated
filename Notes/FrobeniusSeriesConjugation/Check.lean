module

import all P.Zeta.F.FrobeniusShareConjugationInvariance
import all P.Zeta.R.RamifiedCorrectionForFrobeniusSeries
import all Notes.FrobeniusSeriesConjugation.Proof
meta import Lean

namespace FrobeniusSeriesConjugationCheck

open FrobeniusSeriesConjugationTeaching
open ZetaTheory.LocalFactors ZetaTheory.LocalFactors.CharacterMap

set_option smartUnfolding false in
example :
    (type_of% @frobeniusShareInvariantByTransport) = (type_of% @frobeniusShare_conj) := rfl
set_option smartUnfolding false in
example :
    (type_of% @frobeniusLogSeriesInvariantByReindexing) =
      (type_of% @frobeniusLogSeries_conj_invariant) := rfl

open Lean
meta section

private def binderModes : Expr → List BinderInfo
  | .forallE _ _ body mode => mode :: binderModes body
  | _ => []

/-- A proof cannot use either original module or one of its private declarations. -/
private partial def findOldDependency (env : Environment)
    (isOriginal canPrune : Name → Bool) (pending : List (Name × List Name))
    (seen : NameSet) : Except String (Option (List Name)) := do
  match pending with
  | [] => return none
  | (declaration, parents) :: rest =>
    let path := declaration :: parents
    if isOriginal declaration then
      return some path.reverse
    if seen.contains declaration || canPrune declaration then
      return ← findOldDependency env isOriginal canPrune rest seen
    let some info := env.checked.get.find? declaration
      | throw s!"Missing kernel declaration during proof audit: {declaration}"
    let next := info.getUsedConstantsAsSet.toArray.toList.map (fun dependency => (dependency, path))
    findOldDependency env isOriginal canPrune (next ++ rest) (seen.insert declaration)

set_option maxHeartbeats 6000000 in
run_cmd do
  let env := (← getEnv).setExporting false
  let some shareIndex := env.getModuleIdx? `P.Zeta.F.FrobeniusShareConjugationInvariance
    | throwError "Missing the original Frobenius share module"
  let some seriesIndex := env.getModuleIdx? `P.Zeta.R.RamifiedCorrectionForFrobeniusSeries
    | throwError "Missing the original Frobenius series module"
  let some teachingIndex := env.getModuleIdx? `Notes.FrobeniusSeriesConjugation.Proof
    | throwError "Missing the separate teaching module"
  unless shareIndex.toNat < seriesIndex.toNat && seriesIndex.toNat < teachingIndex.toNat do
    throwError "Expected the original share and series before the teaching module"
  let hasOwner (idx : ModuleIdx) (name : Name) :=
    (env.getModuleIdxFor? name).any (fun owner => owner.toNat == idx.toNat)
  let isOriginal (name : Name) := hasOwner shareIndex name || hasOwner seriesIndex name
  -- Modules loaded before the first original cannot depend on either original.
  let canPrune (name : Name) :=
    (env.getModuleIdxFor? name).any (fun owner => decide (owner.toNat < shareIndex.toNat))
  let share := ``frobeniusShareInvariantByTransport
  let series := ``frobeniusLogSeriesInvariantByReindexing
  let declarations := [(shareIndex, ``frobeniusShare_conj, share),
    (seriesIndex, ``frobeniusLogSeries_conj_invariant, series)]
  let allowedAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  for (owner, original, readable) in declarations do
    unless hasOwner owner original && hasOwner teachingIndex readable do
      throwError "Wrong source or teaching module for {original} / {readable}"
    let some a := env.checked.get.find? original
      | throwError "Missing original theorem {original}"
    let some b := env.checked.get.find? readable
      | throwError "Missing teaching theorem {readable}"
    unless a.isTheorem && b.isTheorem &&
        a.levelParams.length == b.levelParams.length && binderModes a.type == binderModes b.type do
      throwError "Expected the same theorem and binder modes for {readable}"
    for declaration in [original, readable] do
      let axioms ← collectAxioms declaration
      let unexpected := axioms.filter (fun axiomName => !(allowedAxioms.contains axiomName))
      unless unexpected.isEmpty do
        throwError "Unexpected axioms in {declaration}: {unexpected}"

  for (name, steps) in [(share, [`FrobeniusSeriesConjugationTeaching.conjugationOfFrobeniusPrimes]),
      (series, [share, `FrobeniusSeriesConjugationTeaching.sumConjugatePowerFibre])] do
    let some (.thmInfo result) := env.checked.get.find? name
      | throwError "Missing actual teaching proof body {name}"
    let dependencies := result.value.getUsedConstantsAsSet
    for step in steps do
      unless dependencies.toArray.any (fun dependency =>
          privateToUserName dependency == step && hasOwner teachingIndex dependency) do
        throwError "The result {name} does not use the intended transport step {step}"
  match findOldDependency env isOriginal canPrune [(share, []), (series, [])] {} with
  | .error message => throwError "{message}"
  | .ok (some path) => throwError "The teaching proof uses an original proof module: {path}"
  | .ok none => logInfo "Both exact Frobenius types, native owners, standard axioms and transport steps checked."

end
end FrobeniusSeriesConjugationCheck
