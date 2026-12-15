import P.SpecialPoints.S.SmallIntegerModelsOfAdditiveRelations
import Notes.BoundedIntegerAdditiveModels.Proof
import Lean

namespace BoundedIntegerAdditiveModelsReplay

open BoundedIntegerAdditiveModelsTeaching PureShimuraBounds2.Params

set_option smartUnfolding false in
example :
    (type_of% @boundedRelationsHaveIntegerModel) =
      (type_of% @PureShimuraBounds2.Params.rel) := rfl
set_option smartUnfolding false in
example :
    (type_of% @boundedAdditiveAndEqualityModel) =
      (type_of% @exists_bounded_integer_additive_model) := rfl

open Lean

private def binderModes : Expr → List BinderInfo
  | .forallE _ _ body mode => mode :: binderModes body
  | _ => []

private partial def originalPath (env : Environment) (isOriginal canPrune : Name → Bool)
    (todo : List (Name × List Name)) (seen : NameSet) : Except String (Option (List Name)) := do
  match todo with
  | [] => return none
  | (declaration, parents) :: rest =>
    let path := declaration :: parents
    if isOriginal declaration then
      return some path.reverse
    if seen.contains declaration || canPrune declaration then
      return ← originalPath env isOriginal canPrune rest seen
    let some info := env.checked.get.find? declaration
      | throw s!"Missing kernel declaration during proof-use audit: {declaration}"
    if let .axiomInfo _ := info then
      unless [``propext, ``Classical.choice, ``Quot.sound].contains declaration do
        throw s!"Unexpected opaque proof dependency: {declaration}"
    let next := info.getUsedConstantsAsSet.toArray.toList.map (fun dependency => (dependency, path))
    originalPath env isOriginal canPrune (next ++ rest) (seen.insert declaration)

run_cmd do
  let env := (← getEnv).setExporting false
  let original := `P.SpecialPoints.S.SmallIntegerModelsOfAdditiveRelations
  let teaching := `Notes.BoundedIntegerAdditiveModels.Proof
  let some originalIndex := env.getModuleIdx? original
    | throwError "Missing the original reading-edition module"
  let some teachingIndex := env.getModuleIdx? teaching
    | throwError "Missing the teaching module"
  unless originalIndex.toNat < teachingIndex.toNat do
    throwError "Import the original before the teaching module"
  let hasOwner (idx : ModuleIdx) (decl : Name) :=
    (env.getModuleIdxFor? decl).any (fun owner => owner.toNat == idx.toNat)
  let isOriginal := hasOwner originalIndex
  let isTeaching := hasOwner teachingIndex
  -- The specialized statement keeps the original bound definition, not an old proof.
  let originalBound := ``PureShimuraBounds2.Params.K
  unless isOriginal originalBound do
    throwError "Unexpected owner for the retained bound"
  let forbidden (decl : Name) := isOriginal decl && decl != originalBound
  -- Modules imported earlier cannot contain references to the original proof module.
  let canPrune (decl : Name) :=
    (env.getModuleIdxFor? decl).any (fun owner => decide (owner.toNat < originalIndex.toNat))

  let relationModel := ``boundedRelationsHaveIntegerModel
  let additiveModel := ``boundedAdditiveAndEqualityModel
  let pairs := [(``PureShimuraBounds2.Params.rel, relationModel),
    (``exists_bounded_integer_additive_model, additiveModel)]
  let allowedAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  for (old, readable) in pairs do
    unless isOriginal old && isTeaching readable do
      throwError "Wrong source or teaching module for {old} / {readable}"
    let some (.thmInfo a) := env.checked.get.find? old
      | throwError "Missing original theorem {old}"
    let some (.thmInfo b) := env.checked.get.find? readable
      | throwError "Missing rewritten theorem {readable}"
    unless a.levelParams == b.levelParams && binderModes a.type == binderModes b.type do
      throwError "The original and teaching universe levels or binder modes differ for {readable}"
    -- Exact equality by kernel conversion remains the separate hard rfl check above.
    unless a.type.eqv b.type do
      logInfo "The original and teaching types differ syntactically; the kernel equality check is required above."
    for declaration in [old, readable] do
      let axioms ← collectAxioms declaration
      let unexpected := axioms.filter (fun axiomName => !(allowedAxioms.contains axiomName))
      unless unexpected.isEmpty do
        throwError "Unexpected axioms in {declaration}: {unexpected}"

  let budget := mkPrivateNameCore teaching `BoundedIntegerAdditiveModelsTeaching.successorBudget
  let product := mkPrivateNameCore teaching `BoundedIntegerAdditiveModelsTeaching.absProductBound
  let proofSteps := [(relationModel, [budget, product, ``Int.cast_smul_eq_zsmul,
      ``smul_eq_zero_iff_right]),
    (additiveModel, [relationModel, ``Function.Embedding.nonempty_of_card_le])]
  for (declaration, required) in proofSteps do
    let some (.thmInfo result) := env.checked.get.find? declaration
      | throwError "Missing teaching proof body {declaration}"
    let dependencies := result.value.getUsedConstantsAsSet
    for step in required do
      unless dependencies.contains step do
        throwError "The proof {declaration} does not use the intended step {step}"

  match originalPath env isOriginal canPrune [(relationModel, [])] {} with
  | .error message => throwError "{message}"
  | .ok (some path) => throwError "The bounded-relation proof reaches the original module: {path}"
  | .ok none => pure ()

  match originalPath env forbidden canPrune [(additiveModel, [])] {} with
  | .error message => throwError "{message}"
  | .ok (some path) => throwError "The teaching proof uses an unretained original declaration: {path}"
  | .ok none => logInfo "Two exact original types; named proof steps checked; only the original bound retained."

end BoundedIntegerAdditiveModelsReplay
