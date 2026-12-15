module

import all P.ZeroEstimates.A.AnalyticLinearOdeLocalUniqueness
import all Notes.AnalyticOdeLocalUniqueness.Proof
meta import Lean

namespace AnalyticOdeLocalUniquenessReplay

open AnalyticOdeLocalUniquenessTeaching ZeroEstimates

set_option smartUnfolding false in
example :
    (type_of% @analyticSolutionZeroNearItsZero) =
      (type_of% @eventually_zero_of_analytic_ode) := rfl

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
  let original := `P.ZeroEstimates.A.AnalyticLinearOdeLocalUniqueness
  let teaching := `Notes.AnalyticOdeLocalUniqueness.Proof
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

  let endpoint := ``analyticSolutionZeroNearItsZero
  let oldEndpoint := ``eventually_zero_of_analytic_ode
  let pairs := [(oldEndpoint, endpoint)]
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
    -- Kernel conversion of the exact theorem types is required by the rfl check above.
    unless a.type.eqv b.type do
      logInfo "The original and teaching types differ syntactically; the kernel equality check is required above."
    for declaration in [old, readable] do
      let axioms ← collectAxioms declaration
      let unexpected := axioms.filter (fun axiomName => !(allowedAxioms.contains axiomName))
      unless unexpected.isEmpty do
        throwError "Unexpected axioms in {declaration}: {unexpected}"

  let punctured := mkPrivateNameCore teaching
    `AnalyticOdeLocalUniquenessTeaching.puncturedLeadingTerm
  let proofSteps := [(endpoint,
      [punctured, ``AnalyticAt.exists_eventuallyEq_pow_smul_nonzero_iff, ``tendsto_nhds_unique]),
    (punctured, [``HasDerivAt.pow, ``HasDerivAt.mul, ``mul_left_cancel₀])]
  for (declaration, required) in proofSteps do
    unless isTeaching declaration do
      throwError "Wrong teaching module for {declaration}"
    let some (.thmInfo result) := env.checked.get.find? declaration
      | throwError "Missing teaching proof body {declaration}"
    let dependencies := result.value.getUsedConstantsAsSet
    for step in required do
      unless dependencies.contains step do
        throwError "The proof {declaration} does not use the intended step {step}"

  match originalPath env isOriginal canPrune [(endpoint, [])] {} with
  | .error message => throwError "{message}"
  | .ok (some path) => throwError "The teaching proof uses the original proof module: {path}"
  | .ok none => logInfo "Exact original type; punctured identity and limit checked; original proof module isolated."

end
end AnalyticOdeLocalUniquenessReplay
