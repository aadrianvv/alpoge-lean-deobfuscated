module

import P.Consequences.D.DiscriminantTranslationInvariance
import P.Vojta.G.GrowthIterationAndJumpClosure
import all P.Consequences.R.RootFreeBlocksAndPolynomialTranslation
import all Notes.RootFreeMahler.Proof
meta import Lean

namespace RootFreeMahlerReplay

open Lean
meta section

private def expectedRawPrefixType : Prop :=
  ∀ G : ℕ → ℕ, ArithmeticResults.HomogeneousMap.RestrictedValueMahlerBound G →
    ArithmeticResults.HomogeneousMap.PrimitivePowerfulValueObstruction (fun r => (r + 1) * (3 * G r + 1))

private def binderModes : Expr → List BinderInfo
  | .forallE _ _ body mode => mode :: binderModes body
  | _ => []

/-- A module imported before the original cannot depend on the original. -/
private partial def forbiddenPath (env : Environment) (source : ModuleIdx)
    (blocked : NameSet) (pending : List (Name × List Name)) (seen : NameSet) :
    Except String (Option (List Name)) := do
  match pending with
  | [] => return none
  | (declaration, parents) :: rest =>
    let path := declaration :: parents
    let owner := env.getModuleIdxFor? declaration
    if blocked.contains declaration || owner.any (fun idx => idx.toNat == source.toNat) then
      return some path.reverse
    if seen.contains declaration || owner.any (fun idx => decide (idx.toNat < source.toNat)) then
      return ← forbiddenPath env source blocked rest seen
    let some info := env.checked.get.find? declaration
      | throw s!"Missing kernel declaration during proof-use audit: {declaration}"
    if let .axiomInfo _ := info then
      throw s!"Cannot inspect dependency at or after the original module: {declaration}"
    let next := info.getUsedConstantsAsSet.toArray.toList.map (fun dependency => (dependency, path))
    forbiddenPath env source blocked (next ++ rest) (seen.insert declaration)

run_cmd do
  let env := (← getEnv).setExporting false
  let source := `P.Consequences.R.RootFreeBlocksAndPolynomialTranslation
  let teaching := `Notes.RootFreeMahler.Proof
  let some sourceIndex := env.getModuleIdx? source | throwError "Missing the original module"
  let some teachingIndex := env.getModuleIdx? teaching | throwError "Missing the teaching module"
  unless sourceIndex.toNat < teachingIndex.toNat do
    throwError "Import the original before the teaching module"
  let retained := [`P.Consequences.D.DiscriminantTranslationInvariance,
    `P.Vojta.G.GrowthIterationAndJumpClosure]
  for moduleName in retained do
    unless (env.getModuleIdx? moduleName).any (fun idx => decide (idx.toNat < sourceIndex.toNat)) do
      throwError "A retained input must not use the replaced source module: {moduleName}"
  let original := ``ArithmeticResults.HomogeneousMap.derive_primitive_value_bound
  let adapted := ``RootFreeMahlerTeaching.primitivePowerfulObstructionFromMahler
  let block := mkPrivateNameCore teaching `RootFreeMahlerTeaching.findRootFreeBlock
  let shiftedPrimitive := mkPrivateNameCore teaching `RootFreeMahlerTeaching.primitiveAfterShift
  let rootNorm := mkPrivateNameCore teaching `RootFreeMahlerTeaching.rootNormLeMahler
  let budget := mkPrivateNameCore teaching `RootFreeMahlerTeaching.blockBudgetFitsLift
  let raw := mkPrivateNameCore teaching `RootFreeMahlerTeaching.rawPrefixObstruction
  unless (env.getModuleIdxFor? raw).any (fun idx => idx.toNat == teachingIndex.toNat) do
    throwError "Wrong teaching module for the private prefix argument"
  let statementAlias := ``ArithmeticResults.HomogeneousMap.PowerfulObstructionFromMahler
  let paired := [
    (mkPrivateNameCore source `ArithmeticResults.HomogeneousMap.exists_root_free_block, block),
    (mkPrivateNameCore source `ArithmeticResults.HomogeneousMap.is_primitive_taylor, shiftedPrimitive),
    (mkPrivateNameCore source `ArithmeticResults.HomogeneousMap.norm_root_le_mahler_measure, rootNorm),
    (mkPrivateNameCore source `ArithmeticResults.HomogeneousMap.root_free_block_length_le_lift, budget),
    (original, adapted)]
  let allowedAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  for (old, readable) in paired do
    unless (env.getModuleIdxFor? old).any (fun idx => idx.toNat == sourceIndex.toNat) do
      throwError "Wrong source module for {old}"
    unless (env.getModuleIdxFor? readable).any (fun idx => idx.toNat == teachingIndex.toNat) do
      throwError "Wrong teaching module for {readable}"
    let some (.thmInfo a) := env.checked.get.find? old
      | throwError "Missing original proof: {old}"
    let some (.thmInfo b) := env.checked.get.find? readable
      | throwError "Missing teaching proof: {readable}"
    unless a.type.eqv b.type && a.levelParams == b.levelParams &&
        binderModes a.type == binderModes b.type do
      throwError "The original and teaching types differ for {readable}"
    if readable == adapted then
      unless b.type.isConstOf statementAlias do throwError "The original conditional statement alias was replaced"
      let dependencies := b.value.getUsedConstantsAsSet
      let required := [raw, budget]
      for declaration in required do
        unless dependencies.contains declaration do
          throwError "The proof of {readable} bypasses the intended input {declaration}"
    for declaration in [old, readable] do
      let axioms ← collectAxioms declaration
      let unexpected := axioms.filter (fun axiomName => !(allowedAxioms.contains axiomName))
      unless unexpected.isEmpty do
        throwError "Unexpected axioms in {declaration}: {unexpected}"
      logInfo m!"Exact type and standard axioms: {declaration}"
  let some (.thmInfo rawInfo) := env.checked.get.find? raw
    | throwError "Missing the private raw prefix proof"
  let some (.defnInfo expected) := env.checked.get.find? ``expectedRawPrefixType
    | throwError "Missing the expected raw prefix type"
  unless rawInfo.type.eqv expected.value && rawInfo.levelParams.isEmpty &&
      binderModes rawInfo.type == binderModes expected.value do
    throwError "The private raw prefix interface changed"
  let rawDependencies := rawInfo.value.getUsedConstantsAsSet
  for declaration in [block, shiftedPrimitive, rootNorm, ``ArithmeticResults.discr_comp_add_const] do
    unless rawDependencies.contains declaration do
      throwError "The private prefix proof bypasses the intended input {declaration}"
  let rawAxioms ← collectAxioms raw
  unless rawAxioms.all (fun a => allowedAxioms.contains a) do
    throwError "Unexpected axioms in the private prefix proof: {rawAxioms}"
  match forbiddenPath env sourceIndex (({} : NameSet).insert budget) [(raw, [])] {} with
  | .error message => throwError "{message}"
  | .ok (some path) => throwError "The raw prefix proof uses the archive or lift budget: {path}"
  | .ok none => logInfo "Exact private prefix type; independent of the growth-lift budget."
  let roots := paired.map fun (_, readable) => (readable, [])
  match forbiddenPath env sourceIndex {} roots {} with
  | .error message => throwError "{message}"
  | .ok (some path) => throwError "The teaching proof uses the original proof module: {path}"
  | .ok none => logInfo "Five exact original types; named proof inputs checked; original proof module isolated."

end
end RootFreeMahlerReplay
