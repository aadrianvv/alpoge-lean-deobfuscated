import P.SpecialPoints.O.OptimalSubvarietyPullbackTransfer
import Notes.OptimalDefectPullback.Proof
import Lean

namespace OptimalDefectPullbackReplay

open Lean Lean.Elab.Command
open PureShimuraBounds2.B.OptimalityTransfer OptimalDefectPullbackTeaching

private def binderModes : Expr → List BinderInfo
  | .forallE _ _ body mode => mode :: binderModes body
  | _ => []

private def theoremInfo (env : Environment) (declaration : Name) : CommandElabM TheoremVal := do
  let some (.thmInfo info) := env.checked.get.find? declaration
    | throwError "Missing theorem body: {declaration}"
  return info

private def compareTypes (env : Environment) (old readable : Name) : CommandElabM Unit := do
  let a ← theoremInfo env old
  let b ← theoremInfo env readable
  unless a.levelParams == b.levelParams && binderModes a.type == binderModes b.type do
    throwError "The universe parameters or binder modes differ for {readable}"
  -- Check rfl : a.type = b.type at the same declared universe parameters.
  let equality := mkApp3 (mkConst ``Eq [1]) (mkSort 0) a.type b.type
  let witness : Declaration := .thmDecl {
    name := readable ++ `sameTypeAsOriginal
    levelParams := a.levelParams
    type := equality
    value := mkApp2 (mkConst ``Eq.refl [1]) (mkSort 0) a.type
  }
  match env.unlockAsync.addDeclCore 200000 1024 witness none (doCheck := true) with
  | .ok _ => pure ()
  | .error _ => throwError "Kernel reflexivity failed: {a.type} versus {b.type}"
  let allowedAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  for d in [old, readable] do
    let extra := (← collectAxioms d).filter (fun n => !(allowedAxioms.contains n))
    unless extra.isEmpty do throwError "Unexpected axioms in {d}: {extra}"

private def proofInput (env : Environment) (declaration expected : Name) : CommandElabM Name := do
  let info ← theoremInfo env declaration
  let inputs := info.value.getUsedConstantsAsSet.toArray.filter fun name =>
    (privateToUserName? name).getD name == expected
  match inputs.toList with
  | [name] => return name
  | _ => throwError "Expected one direct proof input {expected} in {declaration}, got {inputs}"

private def retainedDefinitions : List Name :=
  [``IsIrreducibleClosed, ``chainDim, ``dimensionDefect, ``IsOptimal, ``restrictedPreimage]

/-- Allow the five original definitions, but inspect their bodies too. -/
private partial def collectProofInputs (env : Environment) (source : ModuleIdx)
    (todo : List Name) (seen : NameSet := {}) : Except String NameSet := do
  match todo with
  | [] => pure seen
  | name :: rest =>
    let owner := env.getModuleIdxFor? name
    if owner == some source && !(retainedDefinitions.contains name) then
      throw s!"Original proof-module dependency: {name}"
    if seen.contains name then
      return ← collectProofInputs env source rest seen
    let visited := seen.insert name
    if owner.any (fun m => decide (m.toNat < source.toNat)) then
      return ← collectProofInputs env source rest visited
    let some info := env.checked.get.find? name
      | throw s!"Missing kernel declaration during proof audit: {name}"
    if let .axiomInfo _ := info then
      throw s!"Cannot inspect dependency at or after the original module: {name}"
    collectProofInputs env source (info.getUsedConstantsAsSet.toArray.toList ++ rest) visited

run_cmd do
  let env := (← getEnv).setExporting false
  let some original := env.getModuleIdx? `P.SpecialPoints.O.OptimalSubvarietyPullbackTransfer
    | throwError "Missing the original module"
  let some teaching := env.getModuleIdx? `Notes.OptimalDefectPullback.Proof
    | throwError "Missing the teaching module"
  unless original.toNat < teaching.toNat do
    throwError "Import the original before the teaching module"
  let old := ``first_joint_of_inputs
  let readable := ``optimalRestrictionHasAmbientWitness
  unless env.getModuleIdxFor? old == some original && env.getModuleIdxFor? readable == some teaching do
    throwError "Unexpected source or teaching theorem owner"
  compareTypes env old readable
  let defect ← proofInput env readable `OptimalDefectPullbackTeaching.restrictPreservesDefect
  let dimension ← proofInput env defect `OptimalDefectPullbackTeaching.restrictPreservesChainDim
  for step in [`OptimalDefectPullbackTeaching.liftIrreducible,
      `OptimalDefectPullbackTeaching.restrictIrreducible, `OptimalDefectPullbackTeaching.strictPreimage_iff] do
    let proof ← proofInput env dimension step
    unless env.getModuleIdxFor? proof == some teaching do
      throwError "Unexpected owner for {step}"
  let _ ← proofInput env defect ``IsLeast.csInf_eq
  for proof in [defect, dimension] do
    unless env.getModuleIdxFor? proof == some teaching do throwError "Unexpected owner for {proof}"
  let inputs ← match collectProofInputs env original [readable] with
    | .ok found => pure found
    | .error msg => throwError "{msg}"
  for definition in retainedDefinitions do
    unless env.getModuleIdxFor? definition == some original && inputs.contains definition do
      throwError "The proof does not retain the original {definition}"
    let some (.defnInfo _) := env.checked.get.find? definition
      | throwError "Expected {definition} to be an actual original definition"
  logInfo "Exact original theorem; chain transport and least-special-superset proof checked; only original definitions retained."

end OptimalDefectPullbackReplay
