import Notes.SkolemOrderInduction.Proof
import P.Roth.R.RecurrenceZeroBoundInduction
import Lean

/-!
Compare both new proofs with the actual reversible reading-edition proofs.
The teaching module uses the same statement definitions. It does not import
the old induction module; only this checker does.
-/

open Lean Elab Command

namespace SkolemOrderInductionReplay

private def requireOrigin (decl moduleName : Name) : CommandElabM Unit := do
  let env ← getEnv
  let some idx := env.getModuleIdx? moduleName
    | throwError "Missing the separate module {moduleName}"
  unless env.getModuleIdxFor? decl == some idx do
    throwError "{decl} did not come from {moduleName}"

private def requireDefEq (left right : Expr) (failure : String) : CommandElabM Unit := do
  let equal ← liftTermElabM <| Lean.Meta.withTransparency .all <| Lean.Meta.isDefEq left right
  unless equal do
    throwError "{failure}"

private def checkStandardAxioms (proofName : Name) : CommandElabM Unit := do
  let standard : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let axioms ← collectAxioms proofName
  unless axioms.all standard.contains do
    throwError "Unexpected axioms in {proofName}: {axioms}"
  logInfo m!"{proofName}: {axioms}"

/-- Audit the actual project dependencies and stop only at the preexisting library modules. -/
private def checkIndependentProof (proofName : Name) (shared required : List Name) : CommandElabM Unit := do
  let env ← getEnv
  let libraryRoots : List Name := [`Init, `Lean, `Std, `Mathlib, `Batteries,
    `Aesop, `Qq, `ProofWidgets, `ImportGraph, `Plausible, `LeanSearchClient, `Cli]
  let proofModule := `Notes.SkolemOrderInduction.Proof
  let mut pending : Array Name := #[proofName]
  let mut visited : NameSet := {}
  let mut usedNames : NameSet := {}
  while !pending.isEmpty do
    let name := pending.back!
    pending := pending.pop
    unless visited.contains name do
      visited := visited.insert name
      let userName := privateToUserName name
      usedNames := usedNames.insert userName
      if ((`ArithmeticCore).isPrefixOf userName || (`w439130).isPrefixOf userName) &&
          !(shared.contains name) then
        throwError "Unexpected reading-edition dependency: {name}"
      let mut libraryDependency := false
      if let some originIdx := env.getModuleIdxFor? name then
        let some origin := env.allImportedModuleNames[originIdx.toNat]?
          | throwError "Could not resolve dependency origin for {name}"
        libraryDependency := libraryRoots.any (fun root => root.isPrefixOf origin)
        unless libraryDependency || origin == proofModule || shared.contains name do
          throwError "Unexpected dependency {name} from {origin}"
      unless libraryDependency do
        let info ← getConstInfo name
        for dependency in info.getUsedConstantsAsSet do
          unless visited.contains dependency do
            pending := pending.push dependency
  for stage in required do
    unless usedNames.contains stage do
      throwError "Missing the expected cutoff or period-transfer step {stage}"

set_option smartUnfolding false in
set_option maxHeartbeats 32000000 in
run_cmd do
  let env ← getEnv
  let archivedModule := `P.Roth.R.RecurrenceZeroBoundInduction
  let some archivedIdx := env.getModuleIdx? archivedModule
    | throwError "Missing the actual reading-edition induction module"
  let archivedInduction := ``ArithmeticCore.Roth2.Subspace2.recurrence_zero_bound_by_induction
  requireOrigin archivedInduction archivedModule
  let helperLabel := `ArithmeticCore.Roth2.Subspace2.torsion_bound_mono
  let privateHelpers := env.constants.fold (init := (#[] : Array Name)) fun found name _ =>
    if privateToUserName? name == some helperLabel &&
        env.getModuleIdxFor? name == some archivedIdx then found.push name else found
  let [archivedTorsion] := privateHelpers.toList
    | throwError "Expected exactly one private torsion theorem from {archivedModule}"

  let definitions : List (Name × Name) := [
    (``ArithmeticCore.Roth2.Subspace2.torsionBound2,
      `P.Roth.L.LinearRecurrenceZeroBoundConstants),
    (``ArithmeticCore.Roth2.Subspace2.skolemResiduePeriod,
      `P.Roth.R.RecurrenceZeroPeriodicityConstants),
    (``ArithmeticCore.Roth2.Subspace2.polyCoeffBound,
      `P.Roth.R.RecurrenceZeroPeriodicityConstants),
    (``ArithmeticCore.Roth2.Subspace2.zeroSetConst,
      `P.Roth.R.RecurrenceZeroPeriodicityConstants),
    (``ArithmeticCore.Roth2.Subspace2.zeroThreshold,
      `P.Roth.R.RecurrenceZeroPeriodicityConstants),
    (``ArithmeticCore.Roth2.Subspace2.sumConstA,
      `P.Roth.R.RecurrenceZeroPeriodicityConstants),
    (``ArithmeticCore.Roth2.Subspace2.sumConstC,
      `P.Roth.R.RecurrenceZeroPeriodicityConstants),
    (``ArithmeticCore.Roth2.Subspace2.levelBound,
      `P.Roth.R.RecurrenceZeroPeriodicityConstants),
    (``ArithmeticCore.Roth2.Subspace2.reverseStateRecurrenceStep,
      `P.Roth.I.IntegerRecurrenceZeroComputability),
    (``ArithmeticCore.Roth2.Subspace2.reverseStateRecurrenceTerm,
      `P.Roth.I.IntegerRecurrenceZeroComputability),
    (``ArithmeticCore.Roth2.Subspace2.ZerosPeriodicStrictlyAfter,
      `P.Roth.R.RecurrenceZeroPeriodicityConstants),
    (``ArithmeticCore.Roth2.Subspace2.zeroPeriodicityCutoff,
      `P.Roth.R.RecurrenceZeroPeriodicityConstants),
    (``ArithmeticCore.Roth2.Subspace2.UniformZeroPeriodicity,
      `P.Roth.S.SkolemProblemSpecifications),
    (``ArithmeticCore.Roth2.Subspace2.LastNonzeroRecZerosPeriodicSpec,
      `P.Roth.S.SkolemProblemSpecifications),
    (``ArithmeticCore.Roth2.Subspace2.RecSeqTrailingZeroShiftSpec,
      `P.Roth.S.SkolemProblemSpecifications),
    (``ArithmeticCore.Roth2.Subspace2.SkolemPeriodicZeroBoundReduction,
      `P.Roth.S.SkolemProblemSpecifications)]
  for (decl, sourceModule) in definitions do
    requireOrigin decl sourceModule
    match ← getConstInfo decl with
    | .defnInfo _ => pure ()
    | _ => throwError "Expected shared definition, not a proof: {decl}"
  let sharedNames := definitions.map Prod.fst

  let pairs : List (Name × Name × List Name) := [
    (``SkolemZeroTeaching.torsionBoundNondecreasing, archivedTorsion, []),
    (``SkolemZeroTeaching.periodicZerosAtEveryOrder, archivedInduction, [
      ``SkolemZeroTeaching.torsionBoundNondecreasing, `SkolemZeroTeaching.lowerPeriodDvdSuccessorPeriod,
      `SkolemZeroTeaching.cutoffAtSuccessorOrder, ``Nat.ModEq.of_dvd, ``Nat.ModEq.add_right_cancel'])]
  for (new, archived, required) in pairs do
    requireOrigin new `Notes.SkolemOrderInduction.Proof
    requireOrigin archived archivedModule
    let newInfo ← getConstInfo new
    let oldInfo ← getConstInfo archived
    unless newInfo.isTheorem && oldInfo.isTheorem do
      throwError "Expected proofs: {new}, {archived}"
    requireDefEq newInfo.type oldInfo.type s!"Full type mismatch: {new} vs. {archived}"
    checkStandardAxioms new
    checkStandardAxioms archived
    checkIndependentProof new sharedNames required
  logInfo m!"Checked {definitions.length} shared definition origins and both full theorem types."

end SkolemOrderInductionReplay
