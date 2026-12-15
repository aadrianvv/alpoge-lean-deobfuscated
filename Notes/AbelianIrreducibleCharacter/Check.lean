module

import P.Zeta.I.InducedCharacterPredicates
import all P.Zeta.A.AbelianIrreducibleOneDimensional
import all Notes.AbelianIrreducibleCharacter.Proof
meta import Lean

namespace AbelianIrreducibleCharacterReplay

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
  let source := `P.Zeta.A.AbelianIrreducibleOneDimensional
  let predicates := `P.Zeta.I.InducedCharacterPredicates
  let teaching := `Notes.AbelianIrreducibleCharacter.Proof
  let some sourceIndex := env.getModuleIdx? source | throwError "Missing the original module"
  let some teachingIndex := env.getModuleIdx? teaching | throwError "Missing the teaching module"
  unless sourceIndex.toNat < teachingIndex.toNat do
    throwError "Import the original before the teaching module"
  unless (env.getModuleIdx? predicates).any (fun idx => decide (idx.toNat < sourceIndex.toNat)) do
    throwError "The original irreducibility predicate must precede the original proofs"

  let scalarAction := ``AbelianIrreducibleCharacterTeaching.actionIsScalar
  let dimensionOne := ``AbelianIrreducibleCharacterTeaching.dimensionOneOfScalarAction
  let character := ``AbelianIrreducibleCharacterTeaching.irreducibleCharacterIsLinear
  let pairs := [
    (``ZetaTheory.AbelianIrreducible.exists_scalar_of_irreducible_commutative, scalarAction),
    (``ZetaTheory.AbelianIrreducible.finrank_eq_one_of_scalar, dimensionOne),
    (``ZetaTheory.character_eq_linear_of_commutative, character)]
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

  let inputs := [(scalarAction, [``Module.End.exists_eigenvalue]),
    (dimensionOne, [``finrank_span_singleton]),
    (character, [scalarAction, dimensionOne, ``RingHom.injective,
      ``Module.algebraMap_end_eq_smul_id, ``LinearMap.trace_id])]
  for (proof, required) in inputs do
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
end AbelianIrreducibleCharacterReplay
