module

import all P.Zeta.L.LogDerivDecompositionConstruction
import all Notes.CyclicClassFunctionInversion.Proof
meta import Lean

namespace CyclicClassFunctionInversionReplay

open CyclicClassFunctionInversionTeaching
open ZetaTheory.AuxiliaryInterpolation.LogDerivDecompositionBuild

universe u

-- The two sums carry differently named instances, both obtained by Fintype.ofFinite.
-- Check equality by kernel conversion rather than discarding the instances.
set_option smartUnfolding false in
example {H : Type*} [Group H] [Finite H] :
    finiteCharacterEnumeration H = fintypeCharacters H := rfl

set_option smartUnfolding false in
example :
    (type_of% @finiteCharacterIndex.{u}) = (type_of% @finite_complex_unit_characters.{u}) := rfl

set_option smartUnfolding false in
example :
    (type_of% @recoverClassValueByInducedCharacters) =
      (type_of% @character_inversion_class_function) := rfl

open Lean
meta section

private def binderModes : Expr → List BinderInfo
  | .forallE _ _ body mode => mode :: binderModes body
  | _ => []

/-- Find a dependency on an original declaration, checking proof bodies, not just types. -/
private partial def originalProofPath (env : Environment)
    (isOriginal canPrune : Name → Bool) (pending : List (Name × List Name)) (seen : NameSet) :
    Except String (Option (List Name)) := do
  match pending with
  | [] => return none
  | (declaration, parents) :: rest =>
    let path := declaration :: parents
    if isOriginal declaration then
      return some path.reverse
    if seen.contains declaration || canPrune declaration then
      return ← originalProofPath env isOriginal canPrune rest seen
    let some info := env.checked.get.find? declaration
      | throw s!"Missing kernel declaration during proof-use audit: {declaration}"
    if let .axiomInfo _ := info then
      unless [``propext, ``Classical.choice, ``Quot.sound].contains declaration do
        throw s!"Unexpected opaque proof dependency: {declaration}"
    let next := info.getUsedConstantsAsSet.toArray.toList.map (fun dependency => (dependency, path))
    originalProofPath env isOriginal canPrune (next ++ rest) (seen.insert declaration)

run_cmd do
  let env := (← getEnv).setExporting false
  let original := `P.Zeta.L.LogDerivDecompositionConstruction
  let teaching := `Notes.CyclicClassFunctionInversion.Proof
  let statements := `P.Zeta.I.InducedCharacterStatements
  let some originalIndex := env.getModuleIdx? original
    | throwError "Missing the original reading-edition module"
  let some teachingIndex := env.getModuleIdx? teaching
    | throwError "Missing the teaching module"
  unless originalIndex.toNat < teachingIndex.toNat do
    throwError "Import the original before the teaching module"
  unless (env.getModuleIdx? statements).any (fun idx => decide (idx.toNat < originalIndex.toNat)) do
    throwError "The retained induced-character definitions must precede the original"
  let hasOwner (idx : ModuleIdx) (decl : Name) :=
    (env.getModuleIdxFor? decl).any (fun owner => owner.toNat == idx.toNat)
  let isOriginal := hasOwner originalIndex
  -- A real earlier module cannot contain references to a later original module.
  let canPrune (decl : Name) :=
    (env.getModuleIdxFor? decl).any (fun owner => decide (owner.toNat < originalIndex.toNat))
  let finite := ``finiteCharacterIndex
  let enumeration := ``finiteCharacterEnumeration
  let endpoint := ``recoverClassValueByInducedCharacters
  let declarations := [(``finite_complex_unit_characters, finite),
    (``fintypeCharacters, enumeration), (``character_inversion_class_function, endpoint)]
  let allowedAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  for (old, readable) in declarations do
    unless isOriginal old && hasOwner teachingIndex readable do
      throwError "Wrong source or teaching module for {old} / {readable}"
    let some a := env.checked.get.find? old
      | throwError "Missing original declaration {old}"
    let some b := env.checked.get.find? readable
      | throwError "Missing teaching declaration {readable}"
    unless a.levelParams == b.levelParams && binderModes a.type == binderModes b.type do
      throwError "The original and teaching binder modes differ for {readable}"
    for declaration in [old, readable] do
      let axioms ← collectAxioms declaration
      let unexpected := axioms.filter (fun axiomName => !(allowedAxioms.contains axiomName))
      unless unexpected.isEmpty do
        throwError "Unexpected axioms in {declaration}: {unexpected}"

  let some (.thmInfo result) := env.checked.get.find? endpoint
    | throwError "Missing actual teaching proof body"
  let typeConstants := result.type.getUsedConstantsAsSet
  for law in [``ZetaTheory.cyclicInducedOrthogonality, ``ZetaTheory.inducedCharacterAverage] do
    unless typeConstants.contains law do
      throwError "The original law {law} was replaced"
  let dependencies := result.value.getUsedConstantsAsSet
  for step in [`CyclicClassFunctionInversionTeaching.kernelUsesOnlyChosenClass,
      `CyclicClassFunctionInversionTeaching.kernelTotalMass] do
    unless dependencies.toArray.any (fun dependency =>
        privateToUserName dependency == step && hasOwner teachingIndex dependency) do
      throwError "The result does not use the intended kernel step {step}"
  let roots := declarations.map fun (_, readable) => (readable, [])
  match originalProofPath env isOriginal canPrune roots {} with
  | .error message => throwError "{message}"
  | .ok (some path) => throwError "The teaching proof uses the original proof module: {path}"
  | .ok none => logInfo "Three original interfaces; exact hypotheses and binder modes; original proof module isolated."

end
end CyclicClassFunctionInversionReplay
