module
import all Notes.ProgressionProduct.OriginalSelectedProductBound
import all Notes.ProgressionProduct.SelectedProductUpperBound
meta import Lean

/-!
# Replay the selected-product upper bound

Only the two original radical lemmas and the local product block are
replayed from the hash-checked Edition source. The endpoint module
itself is not imported.
-/

namespace SelectedProductReplay

open Lean
meta section

private def binderModes : Expr → List BinderInfo
  | .forallE _ _ body mode => mode :: binderModes body
  | _ => []

/-- A module cannot depend on a declaration from a later module. -/
private partial def sourcePath (env : Environment) (source : ModuleIdx)
    (pending : List (Name × List Name)) (seen : NameSet) :
    Except String (Option (List Name)) := do
  match pending with
  | [] => return none
  | (declaration, parents) :: rest =>
    let owner := env.getModuleIdxFor? declaration
    let path := declaration :: parents
    if owner.any (fun idx => idx.toNat == source.toNat) then
      return some path.reverse
    if seen.contains declaration || owner.any (fun idx => decide (idx.toNat < source.toNat)) then
      return ← sourcePath env source rest seen
    let some info := env.checked.get.find? declaration
      | throw s!"Missing kernel declaration during proof-use audit: {declaration}"
    if let .axiomInfo _ := info then
      throw s!"Cannot inspect dependency at or after the original excerpt: {declaration}"
    let next := info.getUsedConstantsAsSet.toArray.toList.map (fun dependency => (dependency, path))
    sourcePath env source (next ++ rest) (seen.insert declaration)

set_option maxHeartbeats 4000000 in
run_cmd do
  let env := (← getEnv).setExporting false
  let originalModule := `Notes.ProgressionProduct.OriginalSelectedProductBound
  let adaptedModule := `Notes.ProgressionProduct.SelectedProductUpperBound
  let some originalIndex := env.getModuleIdx? originalModule
    | throwError "Missing the extracted local proof module"
  let some adaptedIndex := env.getModuleIdx? adaptedModule
    | throwError "Missing the adapted product bound"
  unless originalIndex.toNat < adaptedIndex.toNat do
    throwError "Import the original excerpt before the teaching module"
  for endpoint in [`P.Consequences.P.ProgressionEndpointRadicalThreshold,
      `P.Consequences.P.ProgressionEndpointSquareBound] do
    if (env.getModuleIdx? endpoint).isSome then
      throwError "The narrow replay must not import an endpoint module: {endpoint}"
  let comparisons : List (Name × Name) := [
    -- Project 05 · P.M10450 · lines 23–24 · w310170
    (mkPrivateNameCore originalModule `SelectedProductArchive.natural_radical_one_le_one,
      mkPrivateNameCore adaptedModule `ProgressionBoundsTeaching.radicalOneLeOne),
    -- Project 05 · P.M10450 · lines 26–41 · w110958
    (mkPrivateNameCore originalModule `SelectedProductArchive.natural_radical_mul_le9,
      mkPrivateNameCore adaptedModule `ProgressionBoundsTeaching.radicalMulLe),
    -- Project 05 · P.M10450 · lines 120–135 · local w051453
    (``SelectedProductArchive.selectedProductRadicalUpperBound,
      ``ProgressionBoundsTeaching.selectedProductRadicalUpperBound)]
  let allowedAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  for (archived, teaching) in comparisons do
    unless (env.getModuleIdxFor? archived).any (fun idx => idx.toNat == originalIndex.toNat) do
      throwError "{archived} is not declared in the extracted module"
    unless (env.getModuleIdxFor? teaching).any (fun idx => idx.toNat == adaptedIndex.toNat) do
      throwError "{teaching} is not declared in the teaching module"
    let some (.thmInfo archiveInfo) := env.checked.get.find? archived
      | throwError "Missing extracted theorem body: {archived}"
    let some (.thmInfo teachingInfo) := env.checked.get.find? teaching
      | throwError "Missing teaching theorem body: {teaching}"
    unless archiveInfo.levelParams == teachingInfo.levelParams &&
        archiveInfo.type.eqv teachingInfo.type &&
        binderModes archiveInfo.type == binderModes teachingInfo.type do
      throwError "The original and teaching types differ for {teaching}"
    for declaration in [archived, teaching] do
      let axioms ← collectAxioms declaration
      let unexpected := axioms.filter (fun axiomName => !(allowedAxioms.contains axiomName))
      unless unexpected.isEmpty do
        throwError "Unexpected axioms in {declaration}: {unexpected}"
      logInfo m!"Checked {declaration}; axioms: {axioms}"
  let roots := comparisons.map (fun (_, teaching) => (teaching, []))
  match sourcePath env originalIndex roots {} with
  | .error message => throwError "{message}"
  | .ok (some path) => throwError "A teaching proof uses an original proof: {path}"
  | .ok none => logInfo "Three original types match; no teaching proof depends on the excerpt."

end
end SelectedProductReplay
