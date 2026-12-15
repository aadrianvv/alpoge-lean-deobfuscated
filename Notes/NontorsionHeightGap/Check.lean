import Notes.NontorsionHeightGap.Proof
import P.Roth.E.ExplicitHeightGapForNontorsionElements
import Lean

/-!
Compare the exact constants and the actual project-03 height-gap theorem.
Only the checker imports the original proof. The new proof uses the real
local-height and integral-place results, not the original height-gap
declaration or the subspace-theorem proof.
-/

example : ArithmeticCore.Roth2.Subspace2.NonTorsionHeightLowerBound
    ArithmeticCore.Roth2.Subspace2.heightGapDenominator :=
  NontorsionHeightGapTeaching.heightGapOfNotRootOfUnity

open Lean Elab Command in
set_option smartUnfolding false in
set_option maxHeartbeats 32000000 in
run_cmd do
  let env ← getEnv
  let adapted := ``NontorsionHeightGapTeaching.heightGapOfNotRootOfUnity
  let archived := ``ArithmeticCore.Roth2.Subspace2.height_gap_of_not_root_of_unity
  let some proofModule := env.getModuleIdx? `Notes.NontorsionHeightGap.Proof
    | throwError "Missing the local proof module"
  unless env.getModuleIdxFor? adapted == some proofModule do
    throwError "Unexpected origin for {adapted}"
  let some archiveModule := env.getModuleIdx? `P.Roth.E.ExplicitHeightGapForNontorsionElements
    | throwError "Missing the actual reading-edition theorem module"
  unless env.getModuleIdxFor? archived == some archiveModule do
    throwError "Unexpected origin for {archived}"
  let definitions : List (Name × Name) := [
    (``NontorsionHeightGapTeaching.distinctPowerThreshold, ``ArithmeticCore.Roth2.Subspace2.powerCountThreshold),
    (``NontorsionHeightGapTeaching.nonTorsionHeightGapDenominator, ``ArithmeticCore.Roth2.Subspace2.heightGapDenominator)]
  for (left, right) in definitions do
    let l ← getConstInfo left
    let r ← getConstInfo right
    let some lval := l.value? | throwError "Missing definition value for {left}"
    let some rval := r.value? | throwError "Missing definition value for {right}"
    let same ← liftTermElabM do
      Lean.Meta.withTransparency .all do
        return (← Lean.Meta.isDefEq l.type r.type) && (← Lean.Meta.isDefEq lval rval)
    unless same do
      throwError "Constant type or value differs: {left} vs {right}"
  let adaptedInfo ← getConstInfo adapted
  let archivedInfo ← getConstInfo archived
  let sameStatement ← liftTermElabM do
    Lean.Meta.withTransparency .all <| Lean.Meta.isDefEq adaptedInfo.type archivedInfo.type
  unless sameStatement do
    throwError "The full height-gap theorem type differs from the original"

  let allowedAxioms := [``propext, ``Classical.choice, ``Quot.sound]
  for proofName in [adapted, archived] do
    let axioms ← collectAxioms proofName
    let unexpected := axioms.filter fun axiomName => !(allowedAxioms.contains axiomName)
    unless unexpected.isEmpty do
      throwError "Unexpected axioms in {proofName}: {unexpected}"
    logInfo m!"{proofName} — axioms: {axioms}"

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
        if [`P.Roth.E.ExplicitHeightGapForNontorsionElements, `P.Roth.E.EmbeddingNormHeightBound,
            `P.Roth.A.ApproximationFormProductIdentity, `P.Roth.S.SubspaceTheoremCorollaries].contains origin then
          throwError "Unexpected proof dependency {name} from {origin}"
      let some info := env.find? name
        | throwError "Could not inspect dependency {name}"
      for dependency in info.getUsedConstantsAsSet do
        unless seen.contains dependency do
          pending := pending.push dependency

  for stage in [``NontorsionHeightGapTeaching.heightGapOfLocalDomination,
      ``NontorsionHeightGapTeaching.memBoundedRootsOfIntegralSmallConjugates,
      ``NontorsionHeightGapTeaching.cardBoundedPolynomialRootsLe,
      ``CubicDiscriminantTeaching.integralOfFinitePlacesLeOne,
      ``CubicDiscriminantTeaching.paddedFiniteTupleNormHasFiniteSupport,
      ``CubicDiscriminantTeaching.paddedInfiniteNormLeWeightedProduct] do
    unless seen.contains stage do
      throwError "Expected the height-gap proof to use {stage}"
  logInfo "Compared the original height-gap theorem and both exact constants; checked independent counting and local domination"
