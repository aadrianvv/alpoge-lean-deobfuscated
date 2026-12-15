module

import P.Zeta.I.InducedCharacterStatements
import all P.Zeta.C.CharacterPairingPositivity
import all Notes.CharacterPairingPositivity.Proof
meta import Lean

namespace CharacterPairingPositivityReplay

open Lean
meta section

private def binderModes : Expr → List BinderInfo
  | .forallE _ _ body mode => mode :: binderModes body
  | _ => []

/-- A module imported before the original cannot depend on the original. -/
private partial def oldModulePath (env : Environment) (source : ModuleIdx)
    (pending : List (Name × List Name)) (seen : NameSet) :
    Except String (Option (List Name)) := do
  match pending with
  | [] => return none
  | (declaration, parents) :: rest =>
    let path := declaration :: parents
    let owner := env.getModuleIdxFor? declaration
    if owner.any (fun idx => idx.toNat == source.toNat) then
      return some path.reverse
    if seen.contains declaration || owner.any (fun idx => decide (idx.toNat < source.toNat)) then
      return ← oldModulePath env source rest seen
    let some info := env.checked.get.find? declaration
      | throw s!"Missing kernel declaration during proof-use audit: {declaration}"
    if let .axiomInfo _ := info then
      throw s!"Cannot inspect dependency at or after the original module: {declaration}"
    let next := info.getUsedConstantsAsSet.toArray.toList.map (fun dependency => (dependency, path))
    oldModulePath env source (next ++ rest) (seen.insert declaration)

run_cmd do
  let env := (← getEnv).setExporting false
  let source := `P.Zeta.C.CharacterPairingPositivity
  let statements := `P.Zeta.I.InducedCharacterStatements
  let teaching := `Notes.CharacterPairingPositivity.Proof
  let some sourceIndex := env.getModuleIdx? source | throwError "Missing the original module"
  let some teachingIndex := env.getModuleIdx? teaching | throwError "Missing the teaching module"
  unless sourceIndex.toNat < teachingIndex.toNat do
    throwError "Import the original before the teaching module"
  unless (env.getModuleIdx? statements).any (fun idx => decide (idx.toNat < sourceIndex.toNat)) do
    throwError "The original positive-type statement must precede the original proofs"

  let traceOuter := ``CharacterPairingPositivityTeaching.trace_mul_outerProduct
  let rowGram := ``CharacterPairingPositivityTeaching.rowCorrelation_eq_gram
  let pairing := ``CharacterPairingPositivityTeaching.characterPairing_nonnegative
  let gramPositive := mkPrivateNameCore teaching `CharacterPairingPositivityTeaching.orbitGram_posDef
  let traceCertificate :=
    mkPrivateNameCore teaching `CharacterPairingPositivityTeaching.traceAsOrbitCorrelations
  let pairs := [
    (``ZetaTheory.CharacterPositivity.trace_mul_rankOne, traceOuter),
    (``ZetaTheory.CharacterPositivity.sum_vecMul_conj_eq_dotProduct, rowGram),
    (``ZetaTheory.positiveType_character_pairing_nonneg, pairing)]
  let allowedAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  for (old, readable) in pairs do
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
    for declaration in [old, readable] do
      let axioms ← collectAxioms declaration
      let unexpected := axioms.filter (fun axiomName => !(allowedAxioms.contains axiomName))
      unless unexpected.isEmpty do
        throwError "Unexpected axioms in {declaration}: {unexpected}"

  let inputs := [
    (traceOuter, [``Matrix.mul_vecMulVec, ``Matrix.trace_vecMulVec]),
    (rowGram, [``Matrix.star_vecMul]),
    (gramPositive, [``Finset.add_sum_erase, ``Matrix.posSemidef_sum,
      ``Matrix.PosDef.add_posSemidef]),
    (traceCertificate, [gramPositive, traceOuter, rowGram,
      ``Matrix.posSemidef_iff_eq_sum_vecMulVec]),
    (pairing, [traceCertificate, ``Finset.sum_nonneg])]
  for (proof, required) in inputs do
    unless (env.getModuleIdxFor? proof).any (fun idx => idx.toNat == teachingIndex.toNat) do
      throwError "Wrong teaching module for {proof}"
    let some (.thmInfo info) := env.checked.get.find? proof
      | throwError "Missing teaching proof body: {proof}"
    let dependencies := info.value.getUsedConstantsAsSet
    for declaration in required do
      unless dependencies.contains declaration do
        throwError "{proof} does not use the intended input {declaration}"

  let roots := pairs.map fun (_, readable) => (readable, [])
  match oldModulePath env sourceIndex roots {} with
  | .error message => throwError "{message}"
  | .ok (some path) => throwError "The teaching proof uses the original proof module: {path}"
  | .ok none => logInfo "Three exact original types; named proof inputs checked; original proof module isolated."

end
end CharacterPairingPositivityReplay
