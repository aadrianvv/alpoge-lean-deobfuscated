module

import all P.SurfaceInequalities.D.DerivationsUnderEtaleAndUnramifiedMaps
import all Notes.UnramifiedQuotientDerivations.Proof
meta import Lean

namespace UnramifiedQuotientDerivationsReplay

open UnramifiedQuotientDerivationsTeaching
open ArithmeticCore.BogomolovMiyaokaYauTheory.SchemeSetting2.standard_node_properties

set_option smartUnfolding false in
example : (type_of% @derivationVanishesOverUnramified) =
    (type_of% @derivation_eq_zero_of_unramified2) := rfl

set_option smartUnfolding false in
example : (type_of% @descendDerivationAlongSurjection) =
    (type_of% @derivation_descends_to_quotient) := rfl

set_option smartUnfolding false in
example : (type_of% @derivationAndActionVanishOnSpan) =
    (type_of% @span_derivation_annihilator) := rfl

set_option smartUnfolding false in
example : (type_of% @derivationVanishesViaUnramifiedQuotient) =
    (type_of% @derivation_zero_of_unramified_quotient) := rfl

open Lean
meta section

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
  let original := `P.SurfaceInequalities.D.DerivationsUnderEtaleAndUnramifiedMaps
  let teaching := `Notes.UnramifiedQuotientDerivations.Proof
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
  -- Modules imported earlier cannot contain references to the original proof module.
  let canPrune (decl : Name) :=
    (env.getModuleIdxFor? decl).any (fun owner => decide (owner.toNat < originalIndex.toNat))

  let unramified := ``derivationVanishesOverUnramified
  let descent := ``descendDerivationAlongSurjection
  let span := ``derivationAndActionVanishOnSpan
  let endpoint := ``derivationVanishesViaUnramifiedQuotient
  let pairs := [(``derivation_eq_zero_of_unramified2, unramified),
    (``derivation_descends_to_quotient, descent),
    (``span_derivation_annihilator, span),
    (``derivation_zero_of_unramified_quotient, endpoint)]
  let allowedAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  for (old, readable) in pairs do
    unless isOriginal old && isTeaching readable do
      throwError "Wrong source or teaching module for {old} / {readable}"
    let some (.thmInfo a) := env.checked.get.find? old
      | throwError "Missing original theorem {old}"
    let some (.thmInfo b) := env.checked.get.find? readable
      | throwError "Missing rewritten theorem {readable}"
    unless a.type.eqv b.type && a.levelParams == b.levelParams &&
        binderModes a.type == binderModes b.type do
      throwError "The original and teaching types differ for {readable}"
    for declaration in [old, readable] do
      let axioms ← collectAxioms declaration
      let unexpected := axioms.filter (fun axiomName => !(allowedAxioms.contains axiomName))
      unless unexpected.isEmpty do
        throwError "Unexpected axioms in {declaration}: {unexpected}"

  let proofSteps := [(unramified, [``Derivation.liftKaehlerDifferential_comp_D]),
    (descent, [``Function.surjInv, ``Derivation.mk']),
    (span, [``Submodule.span_induction]),
    (endpoint, [unramified, descent, span, ``Module.IsTorsionBySet.module])]
  for (declaration, required) in proofSteps do
    let some (.thmInfo result) := env.checked.get.find? declaration
      | throwError "Missing teaching proof body {declaration}"
    let dependencies := result.value.getUsedConstantsAsSet
    for step in required do
      unless dependencies.contains step do
        throwError "The proof {declaration} does not use the intended step {step}"

  let roots := pairs.map fun (_, readable) => (readable, [])
  match originalPath env isOriginal canPrune roots {} with
  | .error message => throwError "{message}"
  | .ok (some path) => throwError "The teaching proof uses the original proof module: {path}"
  | .ok none => logInfo "Four exact original types; named proof steps checked; original proof module isolated."

end
end UnramifiedQuotientDerivationsReplay
