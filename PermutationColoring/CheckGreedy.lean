module
import all Q.AdditionalResults.P.PermutationLiftsAndCountingEstimates
import all PermutationColoring.Greedy
meta import Lean

/-!
# Replay of the Q.M05996 greedy permutation coloring

Import both theorem bodies but not the private bodies of all of Mathlib.
Compare the original and adapted types, audit both axiom sets, and check
that the adaptation uses no declaration from the source module.
-/

namespace PermutationColoringReplay

open Lean
meta section

private def binderModes : Expr → List BinderInfo
  | .forallE _ _ body mode => mode :: binderModes body
  | _ => []

/-- A dependent module always has a larger index than its imports.
A path into the source module cannot pass through an earlier module. -/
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
    -- A theorem imported without its body can appear as an axiom here.
    if let .axiomInfo _ := info then
      throw s!"Cannot inspect dependency at or after the source module: {declaration}"
    let next := info.getUsedConstantsAsSet.toArray.toList.map (fun dependency => (dependency, path))
    sourcePath env source (next ++ rest) (seen.insert declaration)

set_option maxHeartbeats 4000000 in
run_cmd do
  let env := (← getEnv).setExporting false
  let sourceModule := `Q.AdditionalResults.P.PermutationLiftsAndCountingEstimates
  let teachingModule := `PermutationColoring.Greedy
  let some sourceIndex := env.getModuleIdx? sourceModule
    | throwError "Missing the reversible Q.M05996 module"
  let some teachingIndex := env.getModuleIdx? teachingModule
    | throwError "Missing the permutation coloring teaching module"
  unless sourceIndex.toNat < teachingIndex.toNat do
    throwError "Import the reversible source before the teaching module for this audit"
  -- Project 03 copy · Q.M05996 · lines 30–48 · w300727.
  let reading := ``FiniteConstructions.exists_balanced_pair_coloring
  let teaching := ``PermutationColoringTeaching.properlyColorPermutationMoves
  unless (env.getModuleIdxFor? reading).any (fun idx => idx.toNat == sourceIndex.toNat) do
    throwError "{reading} is not declared in {sourceModule}"
  unless (env.getModuleIdxFor? teaching).any (fun idx => idx.toNat == teachingIndex.toNat) do
    throwError "{teaching} is not declared in {teachingModule}"
  let some (.thmInfo original) := env.checked.get.find? reading
    | throwError "Missing original theorem proof body: {reading}"
  let some (.thmInfo adapted) := env.checked.get.find? teaching
    | throwError "Missing teaching theorem proof body: {teaching}"
  unless adapted.levelParams == original.levelParams &&
      adapted.type.eqv original.type && binderModes adapted.type == binderModes original.type do
    throwError "The original and teaching types differ for {teaching}"
  let allowedAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  for declaration in [reading, teaching] do
    let axioms ← collectAxioms declaration
    let unexpected := axioms.filter (fun axiomName => !(allowedAxioms.contains axiomName))
    unless unexpected.isEmpty do
      throwError "Unexpected axioms in {declaration}: {unexpected}"
    logInfo m!"Checked {declaration}; axioms: {axioms}"
  match sourcePath env sourceIndex [(teaching, [])] {} with
  | .error message => throwError "{message}"
  | .ok (some path) => throwError "The teaching proof uses an original Q.M05996 declaration: {path}"
  | .ok none => logInfo "The original type matches; the teaching proof does not depend on Q.M05996."

end
end PermutationColoringReplay
