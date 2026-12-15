module
import all P.Consequences.E.ExplicitSmallFactorCount
import all ProgressionBounds.SmallFactors
import ProgressionBounds.IntervalPigeonhole
meta import Lean

/-!
# Replay of the P.M52053 small-factor counts and the window handoff

Import both theorem bodies but not the private bodies of all of Mathlib.
Resolve the private budget lemma by its kernel name. Compare both
original types and axiom sets and reject use of the original proofs.
The final example checks the handoff to the merged window lemma.
-/

namespace SmallFactorsReplay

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
  let sourceModule := `P.Consequences.E.ExplicitSmallFactorCount
  let teachingModule := `ProgressionBounds.SmallFactors
  let some sourceIndex := env.getModuleIdx? sourceModule
    | throwError "Missing the reversible P.M52053 module"
  let some teachingIndex := env.getModuleIdx? teachingModule
    | throwError "Missing the small-factor teaching module"
  unless sourceIndex.toNat < teachingIndex.toNat do
    throwError "Import the reversible source before the teaching module for this audit"
  let comparisons : List (Name × Name) := [
    -- Project 05 · P.M52053 · lines 10–32 · w761597
    (mkPrivateNameCore sourceModule `ArithmeticResults.large_factor_count_mul_six_le,
      ``ProgressionBoundsTeaching.largeFactorCountFromProductBudget),
    -- Project 05 · P.M52053 · lines 34–45 · w705546
    (``ArithmeticResults.small_factor_count_of_explicit_bound,
      ``ProgressionBoundsTeaching.manySmallFactorsOfExplicitBound)]
  let allowedAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  for (reading, teaching) in comparisons do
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
    for declaration in [reading, teaching] do
      let axioms ← collectAxioms declaration
      let unexpected := axioms.filter (fun axiomName => !(allowedAxioms.contains axiomName))
      unless unexpected.isEmpty do
        throwError "Unexpected axioms in {declaration}: {unexpected}"
      logInfo m!"Checked {declaration}; axioms: {axioms}"
  let roots := comparisons.map (fun (_, teaching) => (teaching, []))
  match sourcePath env sourceIndex roots {} with
  | .error message => throwError "{message}"
  | .ok (some path) => throwError "A teaching proof uses an original P.M52053 declaration: {path}"
  | .ok none => logInfo "Both original types match; no teaching proof depends on P.M52053."

end
end SmallFactorsReplay

-- The numerical handoff in P.M10450, lines 72–79, using the merged teaching lemma.

namespace ProgressionBoundsTeaching
open scoped BigOperators

example {a k : ℕ} (largeK : 2 ^ 100 ≤ k) (tailLength : k - a = k / 2)
    (r : ℕ → ℕ) (positive : ∀ i ∈ Finset.Ico a k, 0 < r i)
    (budget : ∏ i ∈ Finset.Ico a k, r i ≤ (k / 2) ^ (k / 2) * 4 ^ k) :
    ∃ j, a ≤ j ∧ 30 ≤ (((Finset.Ico a k).filter (fun i => r i ^ 5 ≤ k ^ 6)).filter
      (fun i => j ≤ i ∧ i < j + 600)).card := by
  let G := (Finset.Ico a k).filter (fun i => r i ^ 5 ≤ k ^ 6)
  have size : (Finset.Ico a k).card = k / 2 := by
    rw [Nat.card_Ico]
    exact tailLength
  have enough := manySmallFactorsOfExplicitBound largeK (Finset.Ico a k) r size positive budget
  have quotient : (k - a) / 600 = k / 1200 := by
    rw [tailLength, Nat.div_div_eq_div_mul]
  refine existsWindowWithAtLeast (G := G) (a := a) (b := k) (W := 600) (N := 30)
    (by decide) (Finset.filter_subset _ _) ?_
  rw [quotient]
  exact enough

end ProgressionBoundsTeaching
