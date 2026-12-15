module

import P.Zeta.I.InducedCharacterStatements
import all P.Zeta.F.FiniteAbelianCharacterOrthogonality
import all Notes.CyclicCharacterOrthogonality.Proof
meta import Lean

namespace CyclicCharacterOrthogonalityReplay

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
  let source := `P.Zeta.F.FiniteAbelianCharacterOrthogonality
  let statements := `P.Zeta.I.InducedCharacterStatements
  let teaching := `Notes.CyclicCharacterOrthogonality.Proof
  let some sourceIndex := env.getModuleIdx? source | throwError "Missing the original module"
  let some teachingIndex := env.getModuleIdx? teaching | throwError "Missing the teaching module"
  unless sourceIndex.toNat < teachingIndex.toNat do
    throwError "Import the original before the teaching module"
  unless (env.getModuleIdx? statements).any (fun idx => decide (idx.toNat < sourceIndex.toNat)) do
    throwError "The retained induced-character definitions must precede the original proofs"

  let roots := ``CyclicCharacterOrthogonalityTeaching.complexRootsForGroupExponent
  let dualCard := ``CyclicCharacterOrthogonalityTeaching.dualCardinality
  let finiteDual := ``CyclicCharacterOrthogonalityTeaching.complexDualFinite
  let normOne := ``CyclicCharacterOrthogonalityTeaching.characterValueNormOne
  let conjugateProduct := ``CyclicCharacterOrthogonalityTeaching.conjugateCharacterTimesCharacter
  let identityFilter := ``CyclicCharacterOrthogonalityTeaching.characterSumDetectsIdentity
  let equalityFilter := ``CyclicCharacterOrthogonalityTeaching.characterSumDetectsEquality
  let conjugators := ``CyclicCharacterOrthogonalityTeaching.conjugatorFibreCardinality
  let endpoint := ``CyclicCharacterOrthogonalityTeaching.cyclicInducedCharacterOrthogonality
  let pairs := [
    (``ZetaTheory.DualOrthogonality.hasEnoughRootsOfUnity_exponent2, roots),
    (``ZetaTheory.DualOrthogonality.card_dual_eq_card, dualCard),
    (``ZetaTheory.DualOrthogonality.finite_complex_characters2, finiteDual),
    (``ZetaTheory.DualOrthogonality.norm_eq_one2, normOne),
    (``ZetaTheory.DualOrthogonality.conj_mul_character, conjugateProduct),
    (``ZetaTheory.DualOrthogonality.finsum_characters_apply, identityFilter),
    (``ZetaTheory.DualOrthogonality.finsum_conj_character_mul_character, equalityFilter),
    (``ZetaTheory.card_conjugators_eq, conjugators),
    (``ZetaTheory.cyclic_orthogonality_holds, endpoint)]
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
    if readable == endpoint then
      unless b.type.isConstOf ``ZetaTheory.cyclicInducedOrthogonality do
        throwError "The original bundled statement alias was replaced"
    for declaration in [old, readable] do
      let axioms ← collectAxioms declaration
      let unexpected := axioms.filter (fun axiomName => !(allowedAxioms.contains axiomName))
      unless unexpected.isEmpty do
        throwError "Unexpected axioms in {declaration}: {unexpected}"

  let inputs := [(dualCard, [roots]), (finiteDual, [dualCard]), (conjugateProduct, [normOne]),
    (identityFilter, [dualCard, ``Fintype.sum_equiv,
      ``CommGroup.exists_apply_ne_one_of_hasEnoughRootsOfUnity]),
    (equalityFilter, [conjugateProduct, identityFilter]), (conjugators, [``Nat.card_congr]),
    (endpoint, [equalityFilter, conjugators])]
  for (proof, required) in inputs do
    let some (.thmInfo info) := env.checked.get.find? proof
      | throwError "Missing teaching proof body: {proof}"
    let dependencies := info.value.getUsedConstantsAsSet
    for declaration in required do
      unless dependencies.contains declaration do
        throwError "{proof} does not use the intended input {declaration}"
  let rootsToAudit := pairs.map fun (_, readable) => (readable, [])
  match oldModulePath env sourceIndex rootsToAudit {} with
  | .error message => throwError "{message}"
  | .ok (some path) => throwError "The teaching proof uses the original proof module: {path}"
  | .ok none => logInfo "Nine exact original types; named proof inputs checked; original proof module isolated."

end
end CyclicCharacterOrthogonalityReplay
