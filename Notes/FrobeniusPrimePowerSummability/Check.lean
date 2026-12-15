module

import all P.Zeta.F.FrobeniusShareSeriesBounds
import all Notes.FrobeniusPrimePowerSummability.Proof
meta import Lean

namespace FrobeniusPrimePowerSummabilityReplay

open Lean
open ZetaTheory.LocalFactors.CharacterMap
open ZetaTheory.LocalFactors.CharacterMap.FrobeniusSeriesBounds
open FrobeniusPrimePowerSummabilityTeaching

meta section

private def binderModes : Expr → List BinderInfo
  | .forallE _ _ body mode => mode :: binderModes body
  | _ => []

/-- Collect proof inputs and fail if any comes from the original module. -/
private partial def proofInputs (env : Environment) (original : ModuleIdx)
    (pending : List (Name × List Name)) (seen : NameSet) : Except String NameSet := do
  match pending with
  | [] => return seen
  | (declaration, parents) :: rest =>
    let path := declaration :: parents
    let owner := env.getModuleIdxFor? declaration
    if owner.any (fun idx => idx.toNat == original.toNat) then
      throw s!"Teaching proof uses the original module: {path.reverse}"
    if seen.contains declaration then
      return ← proofInputs env original rest seen
    let visited := seen.insert declaration
    -- Earlier modules cannot have imported the original.
    if owner.any (fun idx => decide (idx.toNat < original.toNat)) then
      return ← proofInputs env original rest visited
    let some info := env.checked.get.find? declaration
      | throw s!"Missing kernel declaration during proof audit: {declaration}"
    if let .axiomInfo _ := info then
      throw s!"Cannot inspect dependency at or after the original module: {declaration}"
    let next := info.getUsedConstantsAsSet.toArray.toList.map (fun dependency => (dependency, path))
    proofInputs env original (next ++ rest) visited

run_cmd do
  let env := (← getEnv).setExporting false
  let source := `P.Zeta.F.FrobeniusShareSeriesBounds
  let teaching := `Notes.FrobeniusPrimePowerSummability.Proof
  let some sourceIndex := env.getModuleIdx? source | throwError "Missing the original module"
  let some teachingIndex := env.getModuleIdx? teaching | throwError "Missing the teaching module"
  unless sourceIndex.toNat < teachingIndex.toNat do
    throwError "Import the original before the teaching module"
  let declarationPairs := [(``frobeniusShare_nonneg3, ``frobeniusShareNonnegative),
    (``frobeniusShare_le_one3, ``frobeniusShareAtMostOne),
    (``summable_log_mul_rpow, ``summableLogWeight),
    (``rpow_neg_mul_le_geometric, ``primePowerDecay),
    (``summable_frobeniusPowerTerm, ``summableFrobeniusPrimePowers)]
  let allowedAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  for (old, readable) in declarationPairs do
    unless (env.getModuleIdxFor? old).any (fun idx => idx.toNat == sourceIndex.toNat) do
      throwError "Wrong source module for {old}"
    unless (env.getModuleIdxFor? readable).any (fun idx => idx.toNat == teachingIndex.toNat) do
      throwError "Wrong teaching module for {readable}"
    let some (.thmInfo a) := env.checked.get.find? old
      | throwError "Missing original theorem: {old}"
    let some (.thmInfo b) := env.checked.get.find? readable
      | throwError "Missing teaching theorem: {readable}"
    unless a.type.eqv b.type && a.levelParams == b.levelParams &&
        binderModes a.type == binderModes b.type do
      throwError "The original and teaching types differ for {readable}"
    for declaration in [old, readable] do
      let axioms ← collectAxioms declaration
      let unexpected := axioms.filter (fun axiomName => !(allowedAxioms.contains axiomName))
      unless unexpected.isEmpty do
        throwError "Unexpected axioms in {declaration}: {unexpected}"

  let some (.thmInfo result) := env.checked.get.find? ``summableFrobeniusPrimePowers
    | throwError "Missing proof of prime-power summability"
  let direct := result.value.getUsedConstantsAsSet.toArray
  for step in [`FrobeniusPrimePowerSummabilityTeaching.summableProductMajorant,
      `FrobeniusPrimePowerSummabilityTeaching.normTermLeProductMajorant,
      ``Summable.of_norm_bounded] do
    unless direct.any (fun n => (privateToUserName? n).getD n == step) do
      throwError "The summability theorem does not use {step}"
  let roots := declarationPairs.map (fun (_, readable) => (readable, []))
  let inputs ← match proofInputs env sourceIndex roots {} with
    | .error message => throwError "{message}"
    | .ok inputs => pure inputs
  for step in [``Nat.card_le_card_of_injective, ``Real.log_le_rpow_div,
      ``Real.summable_nat_rpow, ``Summable.mul_of_nonneg,
      ``summable_geometric_of_lt_one, ``Complex.norm_natCast_cpow_of_pos] do
    unless inputs.contains step do
      throwError "The checked proofs do not use {step}"
  logInfo "Five exact original types; named comparison steps checked; original proof module isolated."

end

end FrobeniusPrimePowerSummabilityReplay
