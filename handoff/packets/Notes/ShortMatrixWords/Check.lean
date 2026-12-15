import P.SpecialPoints.M.MatrixWordSpanningWithDenominators
import Notes.ShortMatrixWords.Proof
import Lean

namespace ShortMatrixWordsReplay

open Lean Lean.Elab.Command
open PureShimuraBounds2.W ShortMatrixWordsTeaching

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

private def checkProofSteps (env : Environment) : CommandElabM Unit := do
  let span ← theoremInfo env ``shortWordsSpanGeneratedAlgebra
  let result ← theoremInfo env ``shortBasisWithIntegerCoordinateNumerators
  let spanSteps := span.value.getUsedConstantsAsSet
  let resultSteps := result.value.getUsedConstantsAsSet
  for step in [``Submodule.finrank_lt_finrank_of_lt, ``Algebra.adjoin_induction] do
    unless spanSteps.contains step do throwError "The short-word proof does not use {step}"
  for step in [``shortWordEntryBound, ``shortWordsSpanGeneratedAlgebra, ``Matrix.adjugate_mul,
      ``Matrix.det_le, ``Matrix.exists_mulVec_eq_zero_iff, ``dotProduct_self_eq_zero] do
    unless resultSteps.contains step do throwError "The coordinate proof does not use {step}"

private def retainedDefinitions : List Name := [``slack]

/-- Allow only the old numeric bound, and inspect its body too. -/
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
  let some original := env.getModuleIdx? `P.SpecialPoints.M.MatrixWordSpanningWithDenominators
    | throwError "Missing the original module"
  let some teaching := env.getModuleIdx? `Notes.ShortMatrixWords.Proof
    | throwError "Missing the teaching module"
  unless original.toNat < teaching.toNat do
    throwError "Import the original before the teaching module"
  let compared := [(``abs_matrix_list_prod_entry_le, ``shortWordEntryBound),
    (``mem_span_words, ``shortWordsSpanGeneratedAlgebra),
    (``generated_app, ``shortBasisWithIntegerCoordinateNumerators)]
  for (old, readable) in compared do
    unless env.getModuleIdxFor? old == some original && env.getModuleIdxFor? readable == some teaching do
      throwError "Unexpected source or teaching theorem owner: {old} versus {readable}"
    compareTypes env old readable
  checkProofSteps env
  let inputs ← match collectProofInputs env original (compared.map Prod.snd) with
    | .ok found => pure found
    | .error msg => throwError "{msg}"
  for definition in retainedDefinitions do
    unless env.getModuleIdxFor? definition == some original && inputs.contains definition do
      throwError "The proof does not retain the original {definition}"
    let some (.defnInfo _) := env.checked.get.find? definition
      | throwError "Expected {definition} to be an actual original definition"
  logInfo "Three original types; short-word span and integer coordinate proof steps checked; only slack retained."

end ShortMatrixWordsReplay
