import P.AdditionalResults.Q.QuadraticLimitFromBoundedDefect
import Notes.CanonicalHeightFromDefect.Proof
import Lean

namespace CanonicalHeightFromDefectReplay

open CanonicalHeightFromDefectTeaching

set_option smartUnfolding false in
example : (type_of% @CanonicalHeights2.P.Quasi.exists_quadratic_limit_of_bounded_defect) =
    (type_of% @existsQuadraticLimitFromBoundedDefect) := rfl
set_option smartUnfolding false in
example : (type_of% @CanonicalHeights2.P.quadratic_limit_of_bounded_defect) =
    (type_of% @canonicalHeightFromBoundedDefect) := rfl
set_option smartUnfolding false in
example : @CanonicalHeights2.canonicalHeight3 = @canonicalHeight := rfl

open Lean Meta
meta section

/-- Some original types are named propositions. Compare the binder modes after reducing them. -/
private def binderModes (type : Expr) : MetaM (List BinderInfo) :=
  forallTelescopeReducing type fun parameters _ =>
    parameters.toList.mapM fun parameter => return (← parameter.fvarId!.getDecl).binderInfo

private partial def originalPath (env : Environment) (originals : List ModuleIdx)
    (firstOriginal : Nat) (pending : List (Name × List Name)) (seen : NameSet) :
    Except String (Option (List Name)) := do
  match pending with
  | [] => return none
  | (declaration, parents) :: rest =>
    let path := declaration :: parents
    let owner := env.getModuleIdxFor? declaration
    if owner.any (fun idx => originals.any fun source => idx.toNat == source.toNat) then
      return some path.reverse
    if seen.contains declaration || owner.any (fun idx => decide (idx.toNat < firstOriginal)) then
      return ← originalPath env originals firstOriginal rest seen
    let some info := env.checked.get.find? declaration
      | throw s!"Missing kernel declaration during proof audit: {declaration}"
    if let .axiomInfo _ := info then
      unless [``propext, ``Classical.choice, ``Quot.sound].contains declaration do
        throw s!"Unexpected opaque proof dependency: {declaration}"
    let next := info.getUsedConstantsAsSet.toArray.toList.map (fun dependency => (dependency, path))
    originalPath env originals firstOriginal (next ++ rest) (seen.insert declaration)

set_option maxHeartbeats 6000000 in
run_cmd do
  let env := (← getEnv).setExporting false
  let source := `P.AdditionalResults.Q.QuadraticLimitFromBoundedDefect
  let heightSpec := `P.Heights.C.CanonicalHeightModelsAndEffectiveBounds
  let teaching := `Notes.CanonicalHeightFromDefect.Proof
  let some sourceIndex := env.getModuleIdx? source | throwError "Missing the original proof module"
  let some specIndex := env.getModuleIdx? heightSpec | throwError "Missing the original height definitions"
  let some teachingIndex := env.getModuleIdx? teaching | throwError "Missing the teaching module"
  unless specIndex.toNat < sourceIndex.toNat && sourceIndex.toNat < teachingIndex.toNat do
    throwError "Import the original before the teaching module"
  let owns (idx : ModuleIdx) (name : Name) :=
    (env.getModuleIdxFor? name).any (fun owner => owner.toNat == idx.toNat)
  unless owns specIndex ``CanonicalHeights2.canonicalHeight3 && owns teachingIndex ``canonicalHeight do
    throwError "Wrong source for the canonical-height definition comparison"
  let general := ``existsQuadraticLimitFromBoundedDefect
  let nonnegative := ``canonicalHeightFromBoundedDefect
  let dyadic := mkPrivateNameCore teaching `CanonicalHeightFromDefectTeaching.dyadicQuadraticApproximation
  let oddGrowth := mkPrivateNameCore teaching `CanonicalHeightFromDefectTeaching.oddMultipleBound
  let multiples := mkPrivateNameCore teaching `CanonicalHeightFromDefectTeaching.quadraticMultiples
  let pairs := [
    (``CanonicalHeights2.P.Quasi.exists_quadratic_limit_of_bounded_defect, general),
    (``CanonicalHeights2.P.quadratic_limit_of_bounded_defect, nonnegative)]
  let allowedAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  for (old, readable) in pairs do
    unless owns sourceIndex old && owns teachingIndex readable do
      throwError "Wrong source or teaching module for {old} / {readable}"
    let some (.thmInfo a) := env.checked.get.find? old
      | throwError "Missing original theorem: {old}"
    let some (.thmInfo b) := env.checked.get.find? readable
      | throwError "Missing teaching theorem: {readable}"
    let (aModes, bModes) ← Lean.Elab.Command.liftTermElabM do
      return (← binderModes a.type, ← binderModes b.type)
    unless a.levelParams == b.levelParams && aModes == bModes do
      throwError "Wrong universe parameters or binder modes for {readable}"
    unless a.type.eqv b.type do
      logInfo m!"Structural type shape differs for {readable}; the kernel equality proved above still holds."
    for declaration in [old, readable] do
      let extra := (← collectAxioms declaration).filter (fun axiomName => !(allowedAxioms.contains axiomName))
      unless extra.isEmpty do
        throwError "Unexpected axioms in {declaration}: {extra}"
  let inputs := [
    (dyadic, [``cauchySeq_of_le_geometric, ``dist_le_of_le_geometric_of_tendsto₀]),
    (general, [dyadic, oddGrowth, multiples, ``tendsto_const_div_atTop_nhds_zero_nat]),
    (nonnegative, [general, ``Filter.Tendsto.limUnder_eq, ``ge_of_tendsto'])]
  for (proof, required) in inputs do
    unless owns teachingIndex proof do
      throwError "Wrong teaching module for {proof}"
    let some (.thmInfo info) := env.checked.get.find? proof
      | throwError "Missing teaching proof body: {proof}"
    let used := info.value.getUsedConstantsAsSet
    for declaration in required do
      unless used.contains declaration do
        throwError "Missing intended proof dependency {declaration} in {proof}"
  match originalPath env [sourceIndex, specIndex] specIndex.toNat [(general, []), (nonnegative, [])] {} with
  | .error message => throwError "{message}"
  | .ok (some path) => throwError "Readable proof uses an original proof module: {path}"
  | .ok none => logInfo "Two exact original types, the same height definition, and the dyadic/odd proof steps checked."

end
end CanonicalHeightFromDefectReplay
