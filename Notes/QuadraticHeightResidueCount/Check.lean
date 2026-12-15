import P.Heights.C.CountingSubgroupPointsModN
import Notes.QuadraticHeightResidueCount.Proof
import Lean

namespace QuadraticHeightResidueCountReplay

open CanonicalHeights2.P.SubringCounting
open QuadraticHeightResidueCountTeaching

set_option smartUnfolding false in
example : (type_of% @exists_mod_coloring_of_rank_le) =
    (type_of% @finiteResiduesModuloTorsion) := rfl
set_option smartUnfolding false in
example : (type_of% @exists_residue_map_mod_torsion) =
    (type_of% @colourFiniteSample) := rfl
set_option smartUnfolding false in
example : (type_of% @fin) = (type_of% @encardLeFromFiniteSubsets) := rfl
set_option smartUnfolding false in
example : (type_of% @low) = (type_of% @nontorsionHeightGap) := rfl
set_option smartUnfolding false in
example : (type_of% @left_independent_input_proof) =
    (type_of% @boundedHeightCount) := rfl

open Lean
meta section

private def binderModes : Expr → List BinderInfo
  | .forallE _ _ body mode => mode :: binderModes body
  | _ => []

/-- A module imported before the original cannot depend on the original. -/
private partial def originalPath (env : Environment) (source : ModuleIdx)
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
      return ← originalPath env source rest seen
    let some info := env.checked.get.find? declaration
      | throw s!"Missing kernel declaration during proof-use audit: {declaration}"
    if let .axiomInfo _ := info then
      unless [``propext, ``Classical.choice, ``Quot.sound].contains declaration do
        throw s!"Unexpected opaque proof dependency: {declaration}"
    let next := info.getUsedConstantsAsSet.toArray.toList.map (fun dependency => (dependency, path))
    originalPath env source (next ++ rest) (seen.insert declaration)

set_option maxHeartbeats 6000000 in
run_cmd do
  let env := (← getEnv).setExporting false
  let source := `P.Heights.C.CountingSubgroupPointsModN
  let teaching := `Notes.QuadraticHeightResidueCount.Proof
  let some sourceIndex := env.getModuleIdx? source | throwError "Missing the original module"
  let some teachingIndex := env.getModuleIdx? teaching | throwError "Missing the teaching module"
  unless sourceIndex.toNat < teachingIndex.toNat do
    throwError "Import the original before the teaching module"
  let owns (idx : ModuleIdx) (name : Name) :=
    (env.getModuleIdxFor? name).any (fun owner => owner.toNat == idx.toNat)
  let residues := ``finiteResiduesModuloTorsion
  let colours := ``colourFiniteSample
  let finiteCount := ``encardLeFromFiniteSubsets
  let gap := ``nontorsionHeightGap
  let count := ``boundedHeightCount
  let sameColour := mkPrivateNameCore teaching
    `QuadraticHeightResidueCountTeaching.differenceOfSameColourHasZeroHeight
  let pairs := [
    (``exists_mod_coloring_of_rank_le, residues),
    (``exists_residue_map_mod_torsion, colours),
    (``fin, finiteCount), (``low, gap), (``left_independent_input_proof, count)]
  let allowedAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  for (old, readable) in pairs do
    unless owns sourceIndex old && owns teachingIndex readable do
      throwError "Wrong source or teaching module for {old} / {readable}"
    let some (.thmInfo a) := env.checked.get.find? old
      | throwError "Missing original theorem: {old}"
    let some (.thmInfo b) := env.checked.get.find? readable
      | throwError "Missing teaching theorem: {readable}"
    unless a.levelParams == b.levelParams && binderModes a.type == binderModes b.type do
      throwError "The original and teaching universe parameters or binder modes differ for {readable}"
    unless a.type.eqv b.type do
      logInfo "Structural type shape differs for {readable}; the kernel equality proved above still holds."
    for declaration in [old, readable] do
      let used ← collectAxioms declaration
      let extra := used.filter (fun axiomName => !(allowedAxioms.contains axiomName))
      unless extra.isEmpty do
        throwError "Unexpected axioms in {declaration}: {extra}"

  let inputs := [
    (residues, [``ZMod.intCast_eq_intCast_iff_dvd_sub, ``Submodule.torsion_int]),
    (colours, [residues]), (finiteCount, [``Set.exists_subset_encard_eq]),
    (gap, [``injective_nsmul_iff_not_isOfFinAddOrder, ``Set.encard_le_encard_of_injOn]),
    (sameColour, [gap]),
    (count, [finiteCount, colours, sameColour, ``Finset.card_le_mul_card_image_of_maps_to])]
  for (proof, required) in inputs do
    unless owns teachingIndex proof do
      throwError "Wrong teaching module for {proof}"
    let some (.thmInfo info) := env.checked.get.find? proof
      | throwError "Missing teaching proof body: {proof}"
    let used := info.value.getUsedConstantsAsSet
    for declaration in required do
      unless used.contains declaration do
        throwError "Missing intended proof dependency {declaration} in {proof}"
  match originalPath env sourceIndex (pairs.map fun (_, readable) => (readable, [])) {} with
  | .error message => throwError "{message}"
  | .ok (some path) => throwError "Readable proof uses the original proof module: {path}"
  | .ok none => logInfo "Five exact original types, standard axioms, and the residue/gap/count proof steps checked."

end
end QuadraticHeightResidueCountReplay
