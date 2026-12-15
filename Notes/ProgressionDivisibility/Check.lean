module
import all P.Consequences.S.SmoothRadicalsOnProgressions
import all Notes.ProgressionDivisibility.Proof
meta import Lean

namespace ProgressionDivisibilityReplay

open Lean
meta section

private def binderModes : Expr → List BinderInfo
  | .forallE _ _ b mode => mode :: binderModes b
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
    if let .axiomInfo _ := info then
      throw s!"Cannot inspect dependency at or after the first original module: {declaration}"
    let next := info.getUsedConstantsAsSet.toArray.toList.map (fun dependency => (dependency, path))
    bannedProofPath env firstBanned banned (next ++ rest) (seen.insert declaration)

run_cmd do
  let env := (← getEnv).setExporting false
  let before := `P.Consequences.P.ProgressionDivisibilityCountBounds
  let source := `P.Consequences.S.SmoothRadicalsOnProgressions
  let adapted := `Notes.ProgressionDivisibility.Proof
  let some beforeIndex := env.getModuleIdx? before | throwError "Missing the original range-count input"
  let some sourceIndex := env.getModuleIdx? source | throwError "Missing the original budget module"
  let some adaptedIndex := env.getModuleIdx? adapted | throwError "Missing the teaching budget module"
  unless beforeIndex.toNat < sourceIndex.toNat && sourceIndex.toNat < adaptedIndex.toNat do
    throwError "Import original Edition modules before the teaching module"
  let comparisons : List (Name × Name) := [
    -- Project 05 · P.M09582 · lines 8–25 · w744450
    (mkPrivateNameCore source `ArithmeticResults.prod_prime_pow_dvd_factorial,
      mkPrivateNameCore adapted `ProgressionBoundsTeaching.floorPrimePowersDvdFactorial),
    -- Project 05 · P.M09582 · lines 27–55 · w548045
    (mkPrivateNameCore source `ArithmeticResults.card_prime_dvd_progression_le,
      ``ProgressionBoundsTeaching.cardPrimeDivisibleInProgressionInterval),
    -- Project 05 · P.M09582 · lines 57–96 · w855454
    (``ArithmeticResults.prod_smooth_radical_progression_le,
      ``ProgressionBoundsTeaching.smallPrimeRadicalProductBudget)]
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
    for declaration in [original, teaching] do
      let axioms ← collectAxioms declaration
      let unexpected := axioms.filter (fun axiomName => !(allowedAxioms.contains axiomName))
      unless unexpected.isEmpty do
        throwError "Unexpected axioms in {declaration}: {unexpected}"
      logInfo m!"Checked {declaration}; axioms: {axioms}"
  let roots := comparisons.map fun (_, teaching) => (teaching, [])
  match bannedProofPath env beforeIndex [beforeIndex, sourceIndex] roots {} with
  | .error message => throwError "{message}"
  | .ok (some path) => throwError "The proof uses an original count or budget module: {path}"
  | .ok none => logInfo "Exact original types; no teaching proof depends on the two original modules."

end
end ProgressionDivisibilityReplay
