module

import all P.Arithmetic.N.NewtonIdentitiesForMultiplicationCharpoly
import all Notes.PowerTracesDetectZero.Proof
meta import Lean

namespace PowerTracesDetectZeroReplay

open Lean ArithmeticCore.FrobeniusProjectiveFiltration PowerTracesDetectZeroTeaching

universe u v w

set_option smartUnfolding false in
example : (type_of% @charpoly_map_eq_prod_embeddings2.{u, v, w}) =
    (type_of% @multiplicationCharpolySplitsOverEmbeddings.{u, v, w}) := rfl

set_option smartUnfolding false in
example : (type_of% @newton_identity_trace_powers.{u, v}) =
    (type_of% @newtonIdentityForPowerTraces.{u, v}) := rfl

set_option smartUnfolding false in
example : (type_of% @eq_zero_of_trace_pow_zero.{u, v}) =
    (type_of% @eqZeroOfFirstPowerTracesZero.{u, v}) := rfl

meta section

private def binderModes : Expr → List BinderInfo
  | .forallE _ _ body mode => mode :: binderModes body
  | _ => []

/-- Reject any proof-body dependence on the original module. -/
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
    -- Modules loaded before the original could not have imported it.
    if owner.any (fun idx => decide (idx.toNat < original.toNat)) then
      return ← proofInputs env original rest visited
    let some info := env.checked.get.find? declaration
      | throw s!"Missing kernel declaration during proof audit: {declaration}"
    if let .axiomInfo _ := info then
      throw s!"Cannot inspect dependency at or after the original: {declaration}"
    let next := info.getUsedConstantsAsSet.toArray.toList.map (fun d => (d, path))
    proofInputs env original (next ++ rest) visited

run_cmd do
  let env := (← getEnv).setExporting false
  let original := `P.Arithmetic.N.NewtonIdentitiesForMultiplicationCharpoly
  let teaching := `Notes.PowerTracesDetectZero.Proof
  let some originalIdx := env.getModuleIdx? original | throwError "Missing the original module"
  let some teachingIdx := env.getModuleIdx? teaching | throwError "Missing the teaching module"
  unless originalIdx.toNat < teachingIdx.toNat do
    throwError "Load the original module before the teaching module"
  let some retainedIdx := env.getModuleIdx? `P.Arithmetic.L.LinearFactorNewtonIdentities
    | throwError "Missing retained linear-factor Newton module"
  let retained := ``newton_identity_prod_linear_factors
  unless (env.getModuleIdxFor? retained).any (fun idx => idx.toNat == retainedIdx.toNat) do
    throwError "Wrong retained owner for {retained}"
  let pairs := [
    (``charpoly_map_eq_prod_embeddings2, ``multiplicationCharpolySplitsOverEmbeddings),
    (``newton_identity_trace_powers, ``newtonIdentityForPowerTraces),
    (``eq_zero_of_trace_pow_zero, ``eqZeroOfFirstPowerTracesZero)]
  let allowedAxioms := [``propext, ``Classical.choice, ``Quot.sound]
  for (old, readable) in pairs do
    unless (env.getModuleIdxFor? old).any (fun idx => idx.toNat == originalIdx.toNat) do
      throwError "Wrong original owner for {old}"
    unless (env.getModuleIdxFor? readable).any (fun idx => idx.toNat == teachingIdx.toNat) do
      throwError "Wrong teaching owner for {readable}"
    let some (.thmInfo a) := env.checked.get.find? old
      | throwError "Missing original theorem: {old}"
    let some (.thmInfo b) := env.checked.get.find? readable
      | throwError "Missing teaching theorem: {readable}"
    unless a.levelParams == b.levelParams && binderModes a.type == binderModes b.type do
      throwError "The original and teaching binder modes or universe parameters differ for {readable}"
    for d in [old, readable] do
      let extra := (← collectAxioms d).filter (fun n => !(allowedAxioms.contains n))
      unless extra.isEmpty do throwError "Unexpected axioms in {d}: {extra}"

  let directProofRequirements := [
    (``multiplicationCharpolySplitsOverEmbeddings, [`PowerTracesDetectZeroTeaching.evalMultiplicationCharpoly,
      ``Algebra.norm_eq_prod_embeddings]),
    (``newtonIdentityForPowerTraces, [``newton_identity_prod_linear_factors, ``trace_eq_sum_embeddings]),
    (``eqZeroOfFirstPowerTracesZero, [``newtonIdentityForPowerTraces,
      `PowerTracesDetectZeroTeaching.evalMultiplicationCharpoly, ``Algebra.norm_eq_zero_iff])]
  for (declaration, needed) in directProofRequirements do
    let some (.thmInfo result) := env.checked.get.find? declaration
      | throwError "Missing teaching proof: {declaration}"
    let used := result.value.getUsedConstantsAsSet.toArray.map (fun n => (privateToUserName? n).getD n)
    for step in needed do
      unless used.contains step do throwError "Proof {declaration} does not use {step}"
  let roots := pairs.map (fun (_, readable) => (readable, []))
  match proofInputs env originalIdx roots {} with
  | .error msg => throwError "{msg}"
  | .ok _ => logInfo "Three exact original theorem interfaces; degree-d recurrence and norm-zero argument checked."

end

end PowerTracesDetectZeroReplay
