import P.Hyperbolicity.B.BallCoveringByRescaling
import Notes.GaussianGridBallCover.Proof
import Lean

namespace GaussianGridBallCoverReplay

-- Exact kernel type equality, allowing only definitional reduction of instances.
set_option smartUnfolding false in
example :
    (type_of% @ArithmeticCore.Hyperbolic2.BallCoveringByRescaling.exists_uniform_ball_cover_card_le) =
      (type_of% @GaussianGridBallCoverTeaching.existsUniformBallCover) := rfl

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
  let source := `P.Hyperbolicity.B.BallCoveringByRescaling
  let teaching := `Notes.GaussianGridBallCover.Proof
  let some sourceIndex := env.getModuleIdx? source | throwError "Missing the original module"
  let some teachingIndex := env.getModuleIdx? teaching | throwError "Missing the teaching module"
  unless sourceIndex.toNat < teachingIndex.toNat do
    throwError "Import the original before the teaching module"
  let old := ``ArithmeticCore.Hyperbolic2.BallCoveringByRescaling.exists_uniform_ball_cover_card_le
  let readable := ``GaussianGridBallCoverTeaching.existsUniformBallCover
  unless (env.getModuleIdxFor? old).any (fun idx => idx.toNat == sourceIndex.toNat) do
    throwError "Wrong source module for {old}"
  unless (env.getModuleIdxFor? readable).any (fun idx => idx.toNat == teachingIndex.toNat) do
    throwError "Wrong teaching module for {readable}"
  let some (.thmInfo a) := env.checked.get.find? old
    | throwError "Missing original proof: {old}"
  let some (.thmInfo b) := env.checked.get.find? readable
    | throwError "Missing teaching proof: {readable}"
  unless a.levelParams == b.levelParams && binderModes a.type == binderModes b.type do
    throwError "The original and teaching declaration binders differ for {readable}"
  if !a.type.eqv b.type then
    logInfo "The elaborated types have different syntax but the exact kernel type equality passed."
  let allowedAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  for declaration in [old, readable] do
    let axioms ← collectAxioms declaration
    let unexpected := axioms.filter (fun axiomName => !(allowedAxioms.contains axiomName))
    unless unexpected.isEmpty do
      throwError "Unexpected axioms in {declaration}: {unexpected}"

  let dependencies := b.value.getUsedConstantsAsSet.toArray
  for required in [`GaussianGridBallCoverTeaching.round_mem_integerBox,
      `GaussianGridBallCoverTeaching.gaussianRoundingError, `GaussianGridBallCoverTeaching.grid_card,
      ``Fintype.mem_piFinset, ``Finset.equivFin, ``dist_pi_lt_iff] do
    unless dependencies.any (fun n => (privateToUserName? n).getD n == required) do
      throwError "The covering proof does not use {required}"
  match oldModulePath env sourceIndex [(readable, [])] {} with
  | .error message => throwError "{message}"
  | .ok (some path) => throwError "The teaching proof uses the original proof module: {path}"
  | .ok none => logInfo "One exact original type; actual grid inputs checked; original proof module isolated."

end
end GaussianGridBallCoverReplay
