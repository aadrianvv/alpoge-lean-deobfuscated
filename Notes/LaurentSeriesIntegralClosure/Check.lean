import P.PureShimura.F.FiniteExtensionsOfLaurentSeriesFields
import Notes.LaurentSeriesIntegralClosure.Proof
import Lean

namespace LaurentSeriesIntegralClosureReplay

open LaurentSeriesIntegralClosureTeaching
open PureShimura2.hCoordBounds.ramanujanIdentities

set_option smartUnfolding false in
example : (type_of% @completeIdealIsMaximalPower) =
    (type_of% @scale2) := rfl

set_option smartUnfolding false in
example : (type_of% @powerSeriesPresentationOfFiniteDedekindExtension) =
    (type_of% @exists_ringEquiv_powerSeries) := rfl

set_option smartUnfolding false in
example : (type_of% @finiteSeparableLaurentPresentation) =
    (type_of% @separable_ext_laurentSeries_equiv) := rfl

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
  let original := `P.PureShimura.F.FiniteExtensionsOfLaurentSeriesFields
  let teaching := `Notes.LaurentSeriesIntegralClosure.Proof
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
  -- These are the earlier evaluation, precompleteness, and idempotent-lifting helpers.
  let retained : List Name := [``PureShimura2.hCoordBounds.ramanujanIdentities.ev, ``PureShimura2.hCoordBounds.ramanujanIdentities.isPrecomplete_map_of_finite,
    ``PureShimura2.hCoordBounds.ramanujanIdentities.isPrecomplete_of_pow, ``PureShimura2.hCoordBounds.ramanujanIdentities.exists_idempotent_lift]
  for declaration in retained do
    unless isOriginal declaration do
      throwError "Unexpected owner for retained helper {declaration}"
  let forbidden (decl : Name) := isOriginal decl && !(retained.contains decl)
  -- Modules imported earlier cannot contain references to the original proof module.
  let canPrune (decl : Name) :=
    (env.getModuleIdxFor? decl).any (fun owner => decide (owner.toNat < originalIndex.toNat))

  let idealPower := ``completeIdealIsMaximalPower
  let powerSeries := ``powerSeriesPresentationOfFiniteDedekindExtension
  let laurentSeries := ``finiteSeparableLaurentPresentation
  let pairs := [(``scale2, idealPower),
    (``exists_ringEquiv_powerSeries, powerSeries), (``separable_ext_laurentSeries_equiv, laurentSeries)]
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

  let proofSteps := [(idealPower, [``Ideal.eq_prime_pow_mul_coprime, ``PureShimura2.hCoordBounds.ramanujanIdentities.exists_idempotent_lift]),
    (powerSeries, [idealPower, ``PureShimura2.hCoordBounds.ramanujanIdentities.ev, ``PureShimura2.hCoordBounds.ramanujanIdentities.isPrecomplete_map_of_finite, ``PureShimura2.hCoordBounds.ramanujanIdentities.isPrecomplete_of_pow,
      ``IsAlgClosed.ringHom_bijective_of_isIntegral]),
    (laurentSeries, [powerSeries, ``IsIntegralClosure.finite,
      ``IsFractionRing.ringEquivOfRingEquiv_algebraMap])]
  for (declaration, required) in proofSteps do
    let some (.thmInfo result) := env.checked.get.find? declaration
      | throwError "Missing teaching proof body {declaration}"
    let dependencies := result.value.getUsedConstantsAsSet
    for step in required do
      unless dependencies.contains step do
        throwError "The proof {declaration} does not use the intended step {step}"

  let roots := pairs.map fun (_, readable) => (readable, [])
  match originalPath env forbidden canPrune roots {} with
  | .error message => throwError "{message}"
  | .ok (some path) => throwError "The teaching proof uses an unretained original declaration: {path}"
  | .ok none => logInfo "Three exact original types; named proof steps checked; only four earlier helpers retained."

end LaurentSeriesIntegralClosureReplay
