import P.Heights.E.ExceptionalPrimesAndDiscriminantBounds
import P.Heights.R.RootsOfUnityAndAckermannHeightEstimates
import Notes.PrimeToPUnity.Proof
import Lean

namespace PrimeToPUnityReplay

open CanonicalHeights2.P.errorSubspace
open CanonicalHeights2.P.FieldPredicate
open PrimeToPUnityTeaching

set_option smartUnfolding false in
example : (type_of% @sum_product_of_injective_placement) =
    (type_of% @absoluteValueFromPadicEmbedding) := rfl
set_option smartUnfolding false in
example : (type_of% @roots_eq_of_dist_lt_one) =
    (type_of% @rootsOfUnityEqOfDistanceLtOne) := rfl

open Lean
meta section

private def binderModes : Expr → List BinderInfo
  | .forallE _ _ body mode => mode :: binderModes body
  | _ => []

/-- A module imported before both originals cannot depend on either original. -/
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

set_option maxHeartbeats 4000000 in
run_cmd do
  let env := (← getEnv).setExporting false
  let norms := `P.Heights.E.ExceptionalPrimesAndDiscriminantBounds
  let roots := `P.Heights.R.RootsOfUnityAndAckermannHeightEstimates
  let teaching := `Notes.PrimeToPUnity.Proof
  let some normsIndex := env.getModuleIdx? norms | throwError "Missing the original p-adic norm module"
  let some rootsIndex := env.getModuleIdx? roots | throwError "Missing the original roots of unity module"
  let some teachingIndex := env.getModuleIdx? teaching | throwError "Missing the teaching module"
  unless normsIndex.toNat < teachingIndex.toNat && rootsIndex.toNat < teachingIndex.toNat do
    throwError "Import both original modules before the teaching module"
  let owns (idx : ModuleIdx) (name : Name) :=
    (env.getModuleIdxFor? name).any (fun owner => owner.toNat == idx.toNat)
  let pullback := ``absoluteValueFromPadicEmbedding
  let separation := ``rootsOfUnityEqOfDistanceLtOne
  let sumBound := mkPrivateNameCore teaching `PrimeToPUnityTeaching.finiteSumBound
  let pairs := [(normsIndex, ``sum_product_of_injective_placement, pullback),
    (rootsIndex, ``roots_eq_of_dist_lt_one, separation)]
  let allowedAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  for (source, old, readable) in pairs do
    unless owns source old && owns teachingIndex readable do
      throwError "Wrong source or teaching module for {old} / {readable}"
    let some (.thmInfo a) := env.checked.get.find? old
      | throwError "Missing original theorem: {old}"
    let some (.thmInfo b) := env.checked.get.find? readable
      | throwError "Missing teaching theorem: {readable}"
    unless a.levelParams == b.levelParams && binderModes a.type == binderModes b.type do
      throwError "Wrong universe parameters or binder modes for {readable}"
    unless a.type.eqv b.type do
      logInfo "Structural type shape differs for {readable}; the kernel equality proved above still holds."
    for declaration in [old, readable] do
      let extra := (← collectAxioms declaration).filter (fun axiomName => !(allowedAxioms.contains axiomName))
      unless extra.isEmpty do
        throwError "Unexpected axioms in {declaration}: {extra}"
  let inputs := [
    (pullback, [``AbsoluteValue.comp, ``Padic.norm_natCast_lt_one_iff, ``Padic.norm_natCast_eq_one_iff]),
    (sumBound, [``IsNonarchimedean.finset_image_add_of_nonempty]),
    (separation, [sumBound, ``mul_geom_sum, ``IsNonarchimedean.add_eq_max_of_ne])]
  for (proof, required) in inputs do
    unless owns teachingIndex proof do
      throwError "Wrong teaching module for {proof}"
    let some (.thmInfo info) := env.checked.get.find? proof
      | throwError "Missing teaching proof body: {proof}"
    let used := info.value.getUsedConstantsAsSet
    for declaration in required do
      unless used.contains declaration do
        throwError "Missing intended proof dependency {declaration} in {proof}"
  let firstOriginal := min normsIndex.toNat rootsIndex.toNat
  match originalPath env [normsIndex, rootsIndex] firstOriginal [(pullback, []), (separation, [])] {} with
  | .error message => throwError "{message}"
  | .ok (some path) => throwError "Readable proof uses an original proof module: {path}"
  | .ok none => logInfo "Two exact original types, standard axioms, and the p-adic norm and geometric-sum proof steps checked."

end
end PrimeToPUnityReplay
