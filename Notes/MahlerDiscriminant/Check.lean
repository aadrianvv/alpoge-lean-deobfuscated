module
import all P.Consequences.D.DiscriminantBoundFromMahlerMeasure
import all Notes.MahlerDiscriminant.Proof
meta import Lean

namespace MahlerDiscriminantReplay

open Lean
meta section

private def binderModes : Expr → List BinderInfo
  | .forallE _ _ body mode => mode :: binderModes body
  | _ => []

/-- A module earlier than the source cannot depend on the source. -/
private partial def oldModulePath (env : Environment) (source : ModuleIdx)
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
      return ← oldModulePath env source rest seen
    let some info := env.checked.get.find? declaration
      | throw s!"Missing kernel declaration during proof-use audit: {declaration}"
    if let .axiomInfo _ := info then
      throw s!"Cannot inspect dependency at or after the original module: {declaration}"
    let next := info.getUsedConstantsAsSet.toArray.toList.map (fun dependency => (dependency, path))
    oldModulePath env source (next ++ rest) (seen.insert declaration)

run_cmd do
  let env := (← getEnv).setExporting false
  let source := `P.Consequences.D.DiscriminantBoundFromMahlerMeasure
  let adapted := `Notes.MahlerDiscriminant.Proof
  let some sourceIndex := env.getModuleIdx? source | throwError "Missing the original module"
  let some adaptedIndex := env.getModuleIdx? adapted | throwError "Missing the teaching module"
  unless sourceIndex.toNat < adaptedIndex.toNat do
    throwError "Import the original module before the teaching module"
  let normProduct := mkPrivateNameCore adapted `MahlerDiscriminantTeaching.normOfMappedProduct
  let distanceBound := mkPrivateNameCore adapted `MahlerDiscriminantTeaching.rootDistanceLeWeightedProduct
  let teachingMain := ``MahlerDiscriminantTeaching.normDiscriminantLeMahlerPower
  let comparisons : List (Name × Name) := [
    -- Project 05 · P.M74247 · lines 11–13 · w825482
    (mkPrivateNameCore source `ArithmeticResults.PolynomialGrowth3.norm_multiset_map_prod, normProduct),
    -- Project 05 · P.M74247 · lines 15–21 · w133483
    (mkPrivateNameCore source `ArithmeticResults.PolynomialGrowth3.norm_sub_le_two_mul_max, distanceBound),
    -- Project 05 · P.M74247 · lines 23–87 · w035628
    (mkPrivateNameCore source `ArithmeticResults.PolynomialGrowth3.norm_discr_le_mahlerMeasure_pow,
      teachingMain)]
  let allowedAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  for (original, teaching) in comparisons do
    unless (env.getModuleIdxFor? original).any (fun idx => idx.toNat == sourceIndex.toNat) do
      throwError "Wrong source module for {original}"
    unless (env.getModuleIdxFor? teaching).any (fun idx => idx.toNat == adaptedIndex.toNat) do
      throwError "Wrong teaching module for {teaching}"
    let some (.thmInfo a) := env.checked.get.find? original
      | throwError "Missing original proof body: {original}"
    let some (.thmInfo b) := env.checked.get.find? teaching
      | throwError "Missing teaching proof body: {teaching}"
    unless a.levelParams == b.levelParams && a.type.eqv b.type &&
        binderModes a.type == binderModes b.type do
      throwError "The original and teaching types differ for {teaching}"
    if teaching == teachingMain then
      let uses := (.thmInfo b : ConstantInfo).getUsedConstantsAsSet
      unless uses.contains normProduct && uses.contains distanceBound do
        throwError "The teaching bound bypasses the new norm or distance proof"
    for declaration in [original, teaching] do
      let axioms ← collectAxioms declaration
      let unexpected := axioms.filter (fun axiomName => !(allowedAxioms.contains axiomName))
      unless unexpected.isEmpty do
        throwError "Unexpected axioms in {declaration}: {unexpected}"
      logInfo m!"Checked {declaration}; axioms: {axioms}"
  let roots := comparisons.map fun (_, teaching) => (teaching, [])
  match oldModulePath env sourceIndex roots {} with
  | .error message => throwError "{message}"
  | .ok (some path) => throwError "The teaching proof uses the original proof module: {path}"
  | .ok none => logInfo "Three exact original types; no teaching proof depends on the original proof module."

end
end MahlerDiscriminantReplay
