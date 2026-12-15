module
-- The retained divisibility proof and tactics must be earlier in the import
-- order than the replaced sources. They are permitted proof dependencies.
import P.Consequences.L.LargePrimesInPerfectPowerProgressions
import Mathlib.Tactic.NormNum
import all P.Consequences.R.RadicalBoundForProgressionProducts
import all P.Consequences.R.RadicalSquareWithSmallPrimeCorrection
import all Notes.ProgressionRadicals.OriginalSelectedWindow
import all Notes.ProgressionRadicals.ProductRadical
import all Notes.ProgressionRadicals.RadicalSquare
import all Notes.ProgressionRadicals.SelectedWindowRadical
meta import Lean

/-!
Compare the two named radical lemmas with their Edition declarations
and the selected-window judgments with the generated source fixture.
Read the teaching proof bodies to check that none use replaced proofs.
-/

namespace ProgressionRadicalsReplay

open Lean
meta section

private def binderModes : Expr → List BinderInfo
  | .forallE _ _ body mode => mode :: binderModes body
  | _ => []

/-- A module cannot depend on a declaration from a later module. -/
private partial def bannedProofPath (env : Environment) (firstBanned : ModuleIdx)
    (banned : List ModuleIdx) (pending : List (Name × List Name)) (seen : NameSet) :
    Except String (Option (List Name)) := do
  match pending with
  | [] => return none
  | (declaration, parents) :: rest =>
    let owner := env.getModuleIdxFor? declaration
    let path := declaration :: parents
    if owner.any (fun idx => banned.any (fun other => idx.toNat == other.toNat)) then
      return some path.reverse
    if seen.contains declaration || owner.any (fun idx => decide (idx.toNat < firstBanned.toNat)) then
      return ← bannedProofPath env firstBanned banned rest seen
    let some info := env.checked.get.find? declaration
      | throw s!"Missing kernel declaration during proof-use audit: {declaration}"
    -- Do not silently skip a late imported theorem whose body is hidden.
    if let .axiomInfo _ := info then
      throw s!"Cannot inspect dependency at or after the first source module: {declaration}"
    let next := info.getUsedConstantsAsSet.toArray.toList.map (fun dependency => (dependency, path))
    bannedProofPath env firstBanned banned (next ++ rest) (seen.insert declaration)

set_option maxHeartbeats 4000000 in
run_cmd do
  let env := (← getEnv).setExporting false
  let index (name : Name) : Elab.Command.CommandElabM ModuleIdx := do
    let some idx := env.getModuleIdx? name | throwError "Missing module {name}"
    return idx
  let lowerSource ← index `P.Consequences.R.RadicalBoundForProgressionProducts
  let upperSource ← index `P.Consequences.R.RadicalSquareWithSmallPrimeCorrection
  let fixture ← index `Notes.ProgressionRadicals.OriginalSelectedWindow
  let lowerTeaching ← index `Notes.ProgressionRadicals.ProductRadical
  let upperTeaching ← index `Notes.ProgressionRadicals.RadicalSquare
  let windowTeaching ← index `Notes.ProgressionRadicals.SelectedWindowRadical
  unless lowerSource.toNat < upperSource.toNat && upperSource.toNat < fixture.toNat &&
      fixture.toNat < lowerTeaching.toNat && fixture.toNat < upperTeaching.toNat &&
        fixture.toNat < windowTeaching.toNat do
    throwError "Load the three source modules before their teaching comparisons"
  for endpoint in [`P.Consequences.P.ProgressionEndpointRadicalThreshold,
      `P.Consequences.P.ProgressionEndpointSquareBound] do
    if (env.getModuleIdx? endpoint).isSome then
      throwError "The narrow replay must not import an endpoint module: {endpoint}"
  let comparisons : List (Name × ModuleIdx × Name × ModuleIdx) := [
    (``ArithmeticResults.progression_product_radical_bound, lowerSource,
      ``ProgressionBoundsTeaching.radicalBoundForProgressionProduct, lowerTeaching),
    (``ArithmeticResults.radical_sq_le_small_radical_mul, upperSource,
      ``ProgressionBoundsTeaching.radicalSquareLeSmallPrimeCorrection, upperTeaching),
    (``SelectedWindowArchive.selectedTermRadicalUpperBound, fixture,
      ``ProgressionBoundsTeaching.selectedTermRadicalUpperBound, windowTeaching),
    (``SelectedWindowArchive.selectedWindowRadicalEstimates, fixture,
      ``ProgressionBoundsTeaching.selectedWindowRadicalEstimates, windowTeaching)]
  let allowedAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  for (reading, readingModule, teaching, teachingModule) in comparisons do
    unless (env.getModuleIdxFor? reading).any (fun idx => idx.toNat == readingModule.toNat) do
      throwError "Wrong source module for {reading}"
    unless (env.getModuleIdxFor? teaching).any (fun idx => idx.toNat == teachingModule.toNat) do
      throwError "Wrong teaching module for {teaching}"
    let some (.thmInfo original) := env.checked.get.find? reading
      | throwError "Missing original theorem proof body: {reading}"
    let some (.thmInfo adapted) := env.checked.get.find? teaching
      | throwError "Missing teaching theorem proof body: {teaching}"
    unless original.levelParams == adapted.levelParams && original.type.eqv adapted.type &&
        binderModes original.type == binderModes adapted.type do
      throwError "The original and teaching types differ for {teaching}"
    for declaration in [reading, teaching] do
      let axioms ← collectAxioms declaration
      let unexpected := axioms.filter (fun axiomName => !(allowedAxioms.contains axiomName))
      unless unexpected.isEmpty do
        throwError "Unexpected axioms in {declaration}: {unexpected}"
      logInfo m!"Checked {declaration}; axioms: {axioms}"
  let roots := comparisons.map fun (_, _, teaching, _) => (teaching, [])
  match bannedProofPath env lowerSource [lowerSource, upperSource, fixture] roots {} with
  | .error message => throwError "{message}"
  | .ok (some path) => throwError "A teaching proof uses an original proof: {path}"
  | .ok none => logInfo "Four types and binder modes match; no teaching proof uses the replaced proofs."

end
end ProgressionRadicalsReplay
