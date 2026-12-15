module

import all P.Zeta.R.RamifiedCorrectionForFrobeniusSeries
import all Notes.RamifiedEulerCorrection.Proof
meta import Lean

namespace RamifiedEulerCorrectionReplay

open Lean
open ZetaTheory ZetaTheory.LocalFactors ZetaTheory.LocalFactors.CharacterMap
open RamifiedEulerCorrection

meta section

private def binderModes : Expr → List BinderInfo
  | .forallE _ _ body mode => mode :: binderModes body
  | _ => []

/-- Inspect type and value dependencies after the original module. Earlier
imported modules cannot contain any proof from it. -/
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
    if owner.any (fun idx => decide (idx.toNat < source.toNat)) then
      return ← proofInputs env source rest visited
    let some info := env.checked.get.find? declaration
      | throw s!"Missing kernel declaration during proof audit: {declaration}"
    if let .axiomInfo _ := info then
      throw s!"Cannot inspect dependency at or after the original module: {declaration}"
    let next := info.getUsedConstantsAsSet.toArray.toList.map (fun dependency => (dependency, path))
    proofInputs env source (next ++ rest) visited

private def userName (name : Name) : Name := (privateToUserName? name).getD name

run_cmd do
  let env := (← getEnv).setExporting false
  let original := `P.Zeta.R.RamifiedCorrectionForFrobeniusSeries
  let teaching := `Notes.RamifiedEulerCorrection.Proof
  let some sourceIndex := env.getModuleIdx? original | throwError "Missing the original module"
  let some teachingIndex := env.getModuleIdx? teaching | throwError "Missing the teaching module"
  unless sourceIndex.toNat < teachingIndex.toNat do
    throwError "Import the original before the teaching module"
  for (definition, owner) in [(``frobeniusPowerTerm, `P.Zeta.F.FrobeniusLogDerivativeData),
      (``ZeroEstimates.frobeniusShare, `P.ZeroEstimates.F.FrobeniusSharesAndKernelPrimeSums),
      (``galoisCharacterRealization, `P.Zeta.G.GaloisCharacterHeckeRealization),
      (``averageFrobeniusValue, `P.Zeta.A.ArtinLogSeriesData),
      (``finiteEulerProd, `P.Zeta.F.FiniteEulerProductAnalyticProperties)] do
    let some index := env.getModuleIdx? owner | throwError "Missing data module {owner}"
    unless (env.getModuleIdxFor? definition).any (fun idx => idx.toNat == index.toNat) do
      throwError "Wrong data owner for {definition}"

  let declarations := [(``hasSum_unramified_log_terms, ``sumOfUnramifiedTerms),
    (``exists_ramified_correction_factor, ``existsRamifiedEulerFactor),
    (``frobenius_series_logDeriv_identity, ``inducedSeriesFromEulerCorrection)]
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

  for (declaration, required) in
      [(``sumOfUnramifiedTerms,
        [`RamifiedEulerCorrection.hasSumAcrossSupport, `RamifiedEulerCorrection.weightedFrobeniusCoefficient]),
       (``existsRamifiedEulerFactor,
        [`RamifiedEulerCorrection.relativeEulerCorrection, ``hasSum_frob_dirichlet_over_rat]),
       (``inducedSeriesFromEulerCorrection,
        [``sumOfUnramifiedTerms, ``existsRamifiedEulerFactor, ``hasDerivAt_artinLogSeries])] do
    let some (.thmInfo info) := env.checked.get.find? declaration
      | throwError "Missing teaching proof: {declaration}"
    let direct := info.value.getUsedConstantsAsSet.toArray.map userName
    for step in required do
      unless direct.contains step do throwError "Missing {step} in the value of {declaration}"

  let roots := declarations.map (fun (_, readable) => (readable, []))
  let inputs ← match proofInputs env sourceIndex roots {} with
    | .error msg => throwError "{msg}"
    | .ok inputs => pure inputs
  let normalizedInputs := inputs.toArray.map userName
  for step in [`RamifiedEulerCorrection.sumThroughPowers, ``sum_frobeniusShare_mul_eq_average,
      ``hasSum_logDeriv_finiteEulerProd, ``average_frob_eq_hecke_char_pow] do
    unless normalizedInputs.contains step do throwError "Missing the prime-power reindexing step {step}"
  logInfo "Three original types and retained data owners; actual shared reindexing and correction proof inputs; no original proof module."

end

end RamifiedEulerCorrectionReplay
