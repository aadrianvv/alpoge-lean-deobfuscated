import Notes.CubicDiscriminantBound.Proof
import P.Roth.D.DiscriminantBoundFromFieldGenerators
import Lean

/-!
Compare the exact statement data and the full theorem with the reading
edition, and audit the axiom and proof dependencies of the two proofs.
Only this checker imports the original discriminant proof.
-/

open Lean Elab Command in
set_option smartUnfolding false in
set_option maxHeartbeats 32000000 in
run_cmd do
  let env ← getEnv
  let adapted := ``CubicDiscriminantTeaching.cubicGeneratorDiscriminantBoundReadably
  let archived := ``ArithmeticCore.Roth2.Subspace2.generator_discr_bound_cube
  let some proofModule := env.getModuleIdx? `Notes.CubicDiscriminantBound.Proof
    | throwError "Missing the local proof module"
  unless env.getModuleIdxFor? adapted == some proofModule do
    throwError "Unexpected origin for {adapted}"
  let some archiveModule := env.getModuleIdx? `P.Roth.D.DiscriminantBoundFromFieldGenerators
    | throwError "Missing the actual reading-edition theorem module"
  unless env.getModuleIdxFor? archived == some archiveModule do
    throwError "Unexpected origin for {archived}"

  let definitions : List (Name × Name) := [
    (``CubicDiscriminantTeaching.finiteTupleNorm, ``ArithmeticCore.Roth2.Subspace2.finiteNorm2),
    (``CubicDiscriminantTeaching.infiniteTupleNorm, ``ArithmeticCore.Roth2.Subspace2.infiniteNorm2),
    (``CubicDiscriminantTeaching.relativeTupleMultiplicativeHeight, ``ArithmeticCore.Roth2.Subspace2.relativeMultiplicativeHeight),
    (``CubicDiscriminantTeaching.generatorAbsoluteLogHeight, ``ArithmeticCore.Roth2.Subspace2.formHeight2),
    (``CubicDiscriminantTeaching.cubicDiscriminantCoefficient, ``ArithmeticCore.Roth2.Subspace2.cubicDegreeBound),
    (``CubicDiscriminantTeaching.generatorDiscriminantBound, ``ArithmeticCore.Roth2.Subspace2.generatorDiscriminantBound),
    (``CubicDiscriminantTeaching.GeneratorDiscriminantBounds, ``ArithmeticCore.Roth2.Subspace2.GeneratorDiscriminantBounds)]
  let some dataModule := env.getModuleIdx? `Notes.CubicDiscriminantBound.StatementData
    | throwError "Missing the local statement data module"
  for (left, right) in definitions do
    unless env.getModuleIdxFor? left == some dataModule do
      throwError "Unexpected statement data origin for {left}"
    let l ← getConstInfo left
    let r ← getConstInfo right
    let sameType ← liftTermElabM do
      Lean.Meta.withTransparency .all <| Lean.Meta.isDefEq l.type r.type
    unless sameType do
      throwError "Statement data type differs: {left} vs {right}"
    let some lval := l.value? | throwError "Missing definition value for {left}"
    let some rval := r.value? | throwError "Missing definition value for {right}"
    let sameValue ← liftTermElabM do
      Lean.Meta.withTransparency .all <| Lean.Meta.isDefEq lval rval
    unless sameValue do
      throwError "Statement data value differs: {left} vs {right}"

  let adaptedInfo ← getConstInfo adapted
  let archivedInfo ← getConstInfo archived
  let sameStatement ← liftTermElabM do
    Lean.Meta.withTransparency .all <| Lean.Meta.isDefEq adaptedInfo.type archivedInfo.type
  unless sameStatement do
    throwError "The full generator-discriminant theorem type differs from the original"

  let allowedAxioms := [``propext, ``Classical.choice, ``Quot.sound]
  for proofName in [adapted, archived] do
    let axioms ← collectAxioms proofName
    let unexpected := axioms.filter fun axiomName => !(allowedAxioms.contains axiomName)
    unless unexpected.isEmpty do
      throwError "Unexpected axioms in {proofName}: {unexpected}"
    logInfo m!"{proofName} — axioms: {axioms}"

  let required : List (Name × Name) := [
    (``CubicDiscriminantTeaching.shortGeneratorProductsSpan, `Notes.CubicDiscriminantBound.ShortGeneratorProducts),
    (``CubicDiscriminantTeaching.existsIncludedBasisOfShortGeneratorProducts, `Notes.CubicDiscriminantBound.ChooseShortGeneratorBasis),
    (``CubicDiscriminantTeaching.generatorIntegralAfterClearingDenominator, `Notes.CubicDiscriminantBound.CommonAlgebraicDenominator),
    (``CubicDiscriminantTeaching.scaledShortGeneratorBasisIntegral, `Notes.CubicDiscriminantBound.IntegralShortGeneratorBasis),
    (``CubicDiscriminantTeaching.embeddingScaledBasisNormLeHeightPower, `Notes.CubicDiscriminantBound.ScaledGeneratorEmbeddingBound),
    (``CubicDiscriminantTeaching.fieldDiscriminantAbsLeScaledBasisBound, `Notes.CubicDiscriminantBound.IntegralBasisDiscriminantEstimate),
    (``CubicDiscriminantTeaching.logFieldDiscriminantLeCubicHeightFromDeterminant, `Notes.CubicDiscriminantBound.CubicDiscriminantFromDeterminant)]
  let allowedModuleRoots : List Name := [`Init, `Lean, `Std, `Mathlib, `Batteries,
    `Aesop, `Qq, `ProofWidgets, `ImportGraph, `Plausible, `LeanSearchClient, `Cli]
  let mut seen : NameSet := {}
  let mut pending : Array Name := #[adapted]
  while !pending.isEmpty do
    let name := pending.back!
    pending := pending.pop
    unless seen.contains name do
      seen := seen.insert name
      if name == archived then
        throwError "The local proof delegates to {archived}"
      if let some originIdx := env.getModuleIdxFor? name then
        let some origin := env.allImportedModuleNames[originIdx.toNat]?
          | throwError "Could not read the origin module of {name}"
        unless (`Notes.CubicDiscriminantBound).isPrefixOf origin ||
            allowedModuleRoots.any (fun root => root.isPrefixOf origin) do
          throwError "The local proof uses {name} from outside the topic or Mathlib: {origin}"
      let some info := env.find? name
        | throwError "Could not inspect dependency {name}"
      for dependency in info.getUsedConstantsAsSet do
        unless seen.contains dependency do
          pending := pending.push dependency

  for (stage, sourceModule) in required do
    let some origin := env.getModuleIdx? sourceModule
      | throwError "Missing teaching stage module {sourceModule}"
    unless env.getModuleIdxFor? stage == some origin do
      throwError "Unexpected origin for teaching stage {stage}"
    unless seen.contains stage do
      throwError "The local proof does not use teaching stage {stage}"
  logInfo "Compared seven exact statement definitions and the actual cubic theorem; the local proof uses all seven teaching stages"
