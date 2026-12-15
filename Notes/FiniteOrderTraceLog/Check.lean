module

import all P.Zeta.T.TraceLogSeriesInverseDeterminant
import all Notes.FiniteOrderTraceLog.Proof
meta import Lean

namespace FiniteOrderTraceLogReplay

open FiniteOrderTraceLogTeaching ZetaTheory.LocalFactors

set_option smartUnfolding false in
example :
    (type_of% @matrixInEigenbasisIsDiagonal) =
      (type_of% @toMatrix_eq_diagonal_of_eigenbasis) := rfl

set_option smartUnfolding false in
example :
    (type_of% @finiteOrderTraceLogGivesInverseDeterminant) =
      (type_of% @exp_trace_log_series_eq_inv_det) := rfl

open Lean
meta section

private def binderModes : Expr → List BinderInfo
  | .forallE _ _ body mode => mode :: binderModes body
  | _ => []

private partial def originalPath (env : Environment) (isOriginal canPrune : Name → Bool)
    (todo : List (Name × List Name)) (seen : NameSet) : Except String (Option (List Name)) := do
  match todo with
  | [] => return none
  | (declaration, parents) :: rest =>
    let path := declaration :: parents
    if isOriginal declaration then
      return some path.reverse
    if seen.contains declaration || canPrune declaration then
      return ← originalPath env isOriginal canPrune rest seen
    let some info := env.checked.get.find? declaration
      | throw s!"Missing kernel declaration during proof-use audit: {declaration}"
    if let .axiomInfo _ := info then
      unless [``propext, ``Classical.choice, ``Quot.sound].contains declaration do
        throw s!"Unexpected opaque proof dependency: {declaration}"
    let next := info.getUsedConstantsAsSet.toArray.toList.map (fun dependency => (dependency, path))
    originalPath env isOriginal canPrune (next ++ rest) (seen.insert declaration)

run_cmd do
  let env := (← getEnv).setExporting false
  let original := `P.Zeta.T.TraceLogSeriesInverseDeterminant
  let teaching := `Notes.FiniteOrderTraceLog.Proof
  let some originalIndex := env.getModuleIdx? original
    | throwError "Missing the original reading-edition module"
  let some teachingIndex := env.getModuleIdx? teaching
    | throwError "Missing the teaching module"
  unless originalIndex.toNat < teachingIndex.toNat do
    throwError "Import the original before the teaching module"
  let hasOwner (idx : ModuleIdx) (decl : Name) :=
    (env.getModuleIdxFor? decl).any (fun owner => owner.toNat == idx.toNat)
  let isOriginal := hasOwner originalIndex
  let isTeaching := hasOwner teachingIndex
  -- Modules imported earlier cannot contain references to the original proof module.
  let canPrune (decl : Name) :=
    (env.getModuleIdxFor? decl).any (fun owner => decide (owner.toNat < originalIndex.toNat))

  let diagonal := ``matrixInEigenbasisIsDiagonal
  let endpoint := ``finiteOrderTraceLogGivesInverseDeterminant
  let pairs := [(``toMatrix_eq_diagonal_of_eigenbasis, diagonal),
    (``exp_trace_log_series_eq_inv_det, endpoint)]
  let allowedAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  for (old, readable) in pairs do
    unless isOriginal old && isTeaching readable do
      throwError "Wrong source or teaching module for {old} / {readable}"
    let some (.thmInfo a) := env.checked.get.find? old
      | throwError "Missing original theorem {old}"
    let some (.thmInfo b) := env.checked.get.find? readable
      | throwError "Missing rewritten theorem {readable}"
    unless a.type.eqv b.type && a.levelParams == b.levelParams &&
        binderModes a.type == binderModes b.type do
      throwError "The original and teaching types differ for {readable}"
    for declaration in [old, readable] do
      let axioms ← collectAxioms declaration
      let unexpected := axioms.filter (fun axiomName => !(allowedAxioms.contains axiomName))
      unless unexpected.isEmpty do
        throwError "Unexpected axioms in {declaration}: {unexpected}"

  let some (.thmInfo result) := env.checked.get.find? endpoint
    | throwError "Missing actual teaching proof body"
  let dependencies := result.value.getUsedConstantsAsSet
  unless dependencies.contains diagonal do
    throwError "The endpoint does not calculate the diagonal matrix entries"
  let scalarStep := `FiniteOrderTraceLogTeaching.sumScalarLogarithms
  let usesStep (step : Name) :=
    dependencies.toArray.find? (fun dependency =>
      privateToUserName dependency == step && isTeaching dependency)
  for step in [`FiniteOrderTraceLogTeaching.finiteOrderEigenbasis,
      `FiniteOrderTraceLogTeaching.powersOnEigenvector, scalarStep] do
    unless (usesStep step).isSome do
      throwError "The endpoint does not use the intended step {step}"
  let some scalarDeclaration := usesStep scalarStep
    | throwError "Missing scalar step"
  let some (.thmInfo scalarProof) := env.checked.get.find? scalarDeclaration
    | throwError "Missing actual scalar proof body"
  let scalarInputs := scalarProof.value.getUsedConstantsAsSet
  for law in [``Complex.hasSum_taylorSeries_neg_log', ``Complex.exp_log] do
    unless scalarInputs.contains law do
      throwError "The scalar step does not use the intended logarithm fact {law}"

  match originalPath env isOriginal canPrune [(diagonal, []), (endpoint, [])] {} with
  | .error message => throwError "{message}"
  | .ok (some path) => throwError "The teaching proof uses the original proof module: {path}"
  | .ok none => logInfo "Two exact original types; named proof steps checked; original proof module isolated."

end
end FiniteOrderTraceLogReplay
