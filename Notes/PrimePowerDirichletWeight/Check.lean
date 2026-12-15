module

import Mathlib.Algebra.CharZero.Infinite
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.RingTheory.RamificationInertia.Inertia
import Mathlib.Tactic.Ring
import all P.Zeta.I.InducedFrobeniusSeriesOverRationals
import all Notes.PrimePowerDirichletWeight.Proof
meta import Lean

namespace PrimePowerDirichletWeightReplay

open Lean
open ZetaTheory.LocalFactors.CharacterMap
open PrimePowerDirichletWeightTeaching

meta section

private def binderModes : Expr → List BinderInfo
  | .forallE _ _ body mode => mode :: binderModes body
  | _ => []

/-- Collect proof inputs while rejecting any dependence on the original proof module. -/
private partial def proofInputs (env : Environment) (source : ModuleIdx)
    (pending : List (Name × List Name)) (seen : NameSet) : Except String NameSet := do
  match pending with
  | [] => return seen
  | (declaration, parents) :: rest =>
    let path := declaration :: parents
    let owner := env.getModuleIdxFor? declaration
    if owner.any (fun idx => idx.toNat == source.toNat) then
      throw s!"The teaching proof uses the original module: {path.reverse}"
    if seen.contains declaration then
      return ← proofInputs env source rest seen
    let visited := seen.insert declaration
    -- Earlier modules cannot have imported the original.
    if owner.any (fun idx => decide (idx.toNat < source.toNat)) then
      return ← proofInputs env source rest visited
    let some info := env.checked.get.find? declaration
      | throw s!"Missing kernel declaration during proof audit: {declaration}"
    if let .axiomInfo _ := info then
      throw s!"Cannot inspect dependency at or after the original module: {declaration}"
    let next := info.getUsedConstantsAsSet.toArray.toList.map (fun dependency => (dependency, path))
    proofInputs env source (next ++ rest) visited

run_cmd do
  let env := (← getEnv).setExporting false
  let original := `P.Zeta.I.InducedFrobeniusSeriesOverRationals
  let teaching := `Notes.PrimePowerDirichletWeight.Proof
  let some sourceIndex := env.getModuleIdx? original | throwError "Missing the original module"
  let some teachingIndex := env.getModuleIdx? teaching | throwError "Missing the teaching module"
  unless sourceIndex.toNat < teachingIndex.toNat do
    throwError "Import the original before the teaching module"
  let declarations := [(``rat_prime_under_unique, ``rationalPrimeBelowUnique),
    (``absNorm_eq_rat_absNorm_pow, ``normIsPositiveRationalNormPower),
    (``log_cpow_term_change_base, ``logarithmicTermOfEqualNaturalPowers)]
  let allowedAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  for (old, readable) in declarations do
    unless (env.getModuleIdxFor? old).any (fun idx => idx.toNat == sourceIndex.toNat) do
      throwError "Wrong source module for {old}"
    unless (env.getModuleIdxFor? readable).any (fun idx => idx.toNat == teachingIndex.toNat) do
      throwError "Wrong teaching module for {readable}"
    let some (.thmInfo a) := env.checked.get.find? old
      | throwError "Missing original theorem: {old}"
    let some (.thmInfo b) := env.checked.get.find? readable
      | throwError "Missing teaching theorem: {readable}"
    unless a.levelParams == b.levelParams && binderModes a.type == binderModes b.type do
      throwError "The original and teaching declaration binders differ for {readable}"
    match Lean.Kernel.isDefEq env {} a.type b.type with
    | .ok true => pure ()
    | _ => throwError "Kernel type mismatch for {readable}: {a.type} versus {b.type}"
    for declaration in [old, readable] do
      let extra := (← collectAxioms declaration).filter (fun n => !(allowedAxioms.contains n))
      unless extra.isEmpty do throwError "Unexpected axioms in {declaration}: {extra}"

  let some (.thmInfo result) := env.checked.get.find? ``logarithmicTermOfEqualNaturalPowers
    | throwError "Missing the teaching equal-power term proof"
  let direct := result.value.getUsedConstantsAsSet.toArray
  for step in [`PrimePowerDirichletWeightTeaching.complexPowerAtNaturalPower,
      `PrimePowerDirichletWeightTeaching.weightedLogOfEqualNaturalPowers] do
    unless direct.any (fun n => (privateToUserName? n).getD n == step) do
      throwError "The equal-power term proof does not use {step}"
  let roots := declarations.map (fun (_, readable) => (readable, []))
  let inputs ← match proofInputs env sourceIndex roots {} with
    | .error msg => throwError "{msg}"
    | .ok inputs => pure inputs
  for step in [``Complex.natCast_cpow_natCast_mul, ``Real.log_pow,
      ``Ideal.inertiaDeg_pos, ``Ideal.absNorm_pow_inertiaDeg] do
    unless inputs.contains step do throwError "The checked proofs do not use {step}"
  logInfo "Three exact original types; positive residue degree and equal-power terms checked; no old proof module."

end

end PrimePowerDirichletWeightReplay
