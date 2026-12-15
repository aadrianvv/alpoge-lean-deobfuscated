module

-- The retained inputs are compiled before the two original proof modules.
import all P.Consequences.P.PowerfulValuesAndPolynomialRigidity
import P.Consequences.F.FieldDiscriminantFromGeneratorHouse
import P.Consequences.M.MahlerMeasureFromRootHeights
import P.Consequences.N.NumberFieldHeightNonnegativity
import P.Vojta.G.GrowthIterationAndJumpClosure
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import all P.Consequences.D.DiscriminantBoundFromMahlerMeasure
import all P.Consequences.M.MahlerMeasureFromHeightBalance
import all Notes.MahlerDiscriminant.Proof
import all Notes.MahlerDiscriminant.IntegerLogBound
import all Notes.MahlerHeightBalance.Proof
import all Notes.MahlerHeightBalance.Endpoint
meta import Lean

/-!
Compare the exact P.M92478 declarations already in the reversible Edition.
The tail extracted from inside the endpoint has no original top-level
declaration. It is checked against an authenticated, temporary source
comparison by the optional replay, not by vendoring the archived proof here.
-/

namespace MahlerHeightBalanceReplay

open Lean
meta section

private def binderModes : Expr → List BinderInfo
  | .forallE _ _ body mode => mode :: binderModes body
  | .letE _ _ _ body _ => binderModes body
  | _ => []

private def requireProofUses (env : Environment) (proof : Name) (required : List Name) :
    Except String Unit := do
  let some (.thmInfo info) := env.checked.get.find? proof
    | throw s!"Missing actual proof body: {proof}"
  let uses := info.value.getUsedConstantsAsSet
  for dependency in required do
    unless uses.contains dependency do
      throw s!"{proof} does not use the required proof {dependency}"

/-- A module imported before the original proofs cannot depend on either proof module. -/
private partial def originalPath (env : Environment) (oldLog oldBalance : ModuleIdx)
    (pending : List (Name × List Name)) (seen : NameSet) :
    Except String (Option (List Name)) := do
  match pending with
  | [] => return none
  | (declaration, parents) :: rest =>
    let owner := env.getModuleIdxFor? declaration
    let path := declaration :: parents
    if owner.any (fun idx => idx.toNat == oldLog.toNat || idx.toNat == oldBalance.toNat) then
      return some path.reverse
    if seen.contains declaration || owner.any (fun idx => decide (idx.toNat < oldLog.toNat)) then
      return ← originalPath env oldLog oldBalance rest seen
    let some info := env.checked.get.find? declaration
      | throw s!"Missing kernel declaration during proof-use audit: {declaration}"
    if let .axiomInfo _ := info then
      throw s!"Cannot inspect dependency at or after the original modules: {declaration}"
    let next := info.getUsedConstantsAsSet.toArray.toList.map (fun dependency => (dependency, path))
    originalPath env oldLog oldBalance (next ++ rest) (seen.insert declaration)

run_cmd do
  let env := (← getEnv).setExporting false
  let oldLogModule := `P.Consequences.D.DiscriminantBoundFromMahlerMeasure
  let oldBalanceModule := `P.Consequences.M.MahlerMeasureFromHeightBalance
  let baseCoreModule := `Notes.MahlerDiscriminant.Proof
  let baseLogModule := `Notes.MahlerDiscriminant.IntegerLogBound
  let teachingProofModule := `Notes.MahlerHeightBalance.Proof
  let teachingEndpointModule := `Notes.MahlerHeightBalance.Endpoint
  let some oldLogIndex := env.getModuleIdx? oldLogModule
    | throwError "Missing the original logarithmic module"
  let some oldBalanceIndex := env.getModuleIdx? oldBalanceModule
    | throwError "Missing the original height-balance module"
  let some baseCoreIndex := env.getModuleIdx? baseCoreModule
    | throwError "Missing the readable complex-discriminant module"
  let some baseLogIndex := env.getModuleIdx? baseLogModule
    | throwError "Missing the readable logarithmic module"
  let some teachingProofIndex := env.getModuleIdx? teachingProofModule
    | throwError "Missing the teaching height-balance proof module"
  let some teachingEndpointIndex := env.getModuleIdx? teachingEndpointModule
    | throwError "Missing the teaching exact endpoint module"
  unless oldLogIndex.toNat < oldBalanceIndex.toNat && oldBalanceIndex.toNat < baseCoreIndex.toNat &&
      baseCoreIndex.toNat < baseLogIndex.toNat && baseLogIndex.toNat < teachingProofIndex.toNat &&
      teachingProofIndex.toNat < teachingEndpointIndex.toNat do
    throwError "Import the originals first, then the readable Mahler base, then the teaching endpoint"
  let retained := [`P.Consequences.P.PowerfulValuesAndPolynomialRigidity,
    `P.Consequences.F.FieldDiscriminantFromGeneratorHouse,
    `P.Consequences.M.MahlerMeasureFromRootHeights, `P.Consequences.N.NumberFieldHeightNonnegativity,
    `P.Vojta.G.GrowthIterationAndJumpClosure]
  for moduleName in retained do
    unless (env.getModuleIdx? moduleName).any (fun idx => decide (idx.toNat < oldLogIndex.toNat)) do
      throwError "A retained input must not use either replaced proof module: {moduleName}"

  let oldScalar :=
    mkPrivateNameCore oldBalanceModule `ArithmeticResults.HomogeneousMap.absorb_height_balance_terms
  let oldEndpoint := ``ArithmeticResults.HomogeneousMap.derive_mahler_bound_of_balance
  let oldLog := ``ArithmeticResults.PolynomialGrowth3.log_discr_le_mahler_bound
  let oldLogAlias := ``ArithmeticResults.PolynomialGrowth3.LogDiscrMahlerBound
  let baseComplex := ``MahlerDiscriminantTeaching.normDiscriminantLeMahlerPower
  let baseLog := ``MahlerDiscriminantTeaching.integerLogDiscriminantLeMahler
  let baseTransport :=
    mkPrivateNameCore baseLogModule `MahlerDiscriminantTeaching.discriminantIntCastToComplex
  let teachingScalar := ``MahlerHeightBalanceTeaching.absorbMahlerHeightFeedback
  let teachingCut := ``MahlerHeightBalanceTeaching.finishMahlerHeightBalance
  let teachingEndpoint := ``MahlerHeightBalanceTeaching.deriveMahlerBoundFromRootHeights
  let teachingBudget :=
    mkPrivateNameCore teachingEndpointModule `MahlerHeightBalanceTeaching.mahlerBudgetFitsGrowthLift
  let teachingScale :=
    mkPrivateNameCore teachingEndpointModule `MahlerHeightBalanceTeaching.nonzeroIntegerScaleGenerates
  let endpointAlias := ``ArithmeticResults.HomogeneousMap.MahlerBoundFromRootHeights
  let owners := [(oldLog, oldLogIndex), (oldEndpoint, oldBalanceIndex),
    (baseComplex, baseCoreIndex), (baseLog, baseLogIndex), (baseTransport, baseLogIndex),
    (teachingScalar, teachingProofIndex), (teachingCut, teachingProofIndex),
    (teachingEndpoint, teachingEndpointIndex), (teachingBudget, teachingEndpointIndex),
    (teachingScale, teachingEndpointIndex)]
  for (declaration, index) in owners do
    unless (env.getModuleIdxFor? declaration).any (fun idx => idx.toNat == index.toNat) do
      throwError "Wrong source module for {declaration}"

  -- Every top-level replacement has an exact original declaration in the Edition.
  let originalPairs := [
    (mkPrivateNameCore oldBalanceModule `ArithmeticResults.HomogeneousMap.complex_height_nonneg,
      mkPrivateNameCore teachingEndpointModule `MahlerHeightBalanceTeaching.complexRootHeightNonneg),
    (mkPrivateNameCore oldBalanceModule `ArithmeticResults.HomogeneousMap.leading_norm_mul_root_le_mahler,
      mkPrivateNameCore teachingEndpointModule `MahlerHeightBalanceTeaching.leadingNormMulRootLeMahler),
    (oldScalar, teachingScalar),
    (mkPrivateNameCore oldBalanceModule `ArithmeticResults.HomogeneousMap.mahler_parameters_le_lift,
      teachingBudget),
    (oldEndpoint, teachingEndpoint)]
  for (original, adapted) in originalPairs do
    unless (env.getModuleIdxFor? original).any (fun idx => idx.toNat == oldBalanceIndex.toNat) do
      throwError "Wrong original source module for {original}"
    let wanted := if adapted == teachingScalar then teachingProofIndex else teachingEndpointIndex
    unless (env.getModuleIdxFor? adapted).any (fun idx => idx.toNat == wanted.toNat) do
      throwError "Wrong teaching source module for {adapted}"

  for (original, adapted) in originalPairs do
    let some (.thmInfo a) := env.checked.get.find? original
      | throwError "Missing original proof: {original}"
    let some (.thmInfo b) := env.checked.get.find? adapted
      | throwError "Missing teaching proof: {adapted}"
    unless a.type.eqv b.type && a.levelParams == b.levelParams && binderModes a.type == binderModes b.type do
      throwError "The original and teaching types differ for {adapted}"
    if adapted == teachingEndpoint then
      unless b.type.isConstOf endpointAlias do throwError "The original endpoint alias was replaced"
    logInfo m!"Exact type: {original} ↔ {adapted}"

  -- Keep the real P.M74247 theorem, not a local replacement, a matching type alone, or a label.
  let some (.defnInfo logStatement) := env.checked.get.find? oldLogAlias
    | throwError "Missing the original logarithmic statement definition"
  let some (.thmInfo oldLogInfo) := env.checked.get.find? oldLog
    | throwError "Missing the original logarithmic proof"
  let some (.thmInfo baseLogInfo) := env.checked.get.find? baseLog
    | throwError "Missing the readable logarithmic proof"
  unless oldLogInfo.type.isConstOf oldLogAlias do throwError "The original logarithmic alias was replaced"
  let fullLogType ← Lean.Elab.Command.liftTermElabM do
    Lean.Meta.isDefEq logStatement.value baseLogInfo.type
  unless fullLogType && oldLogInfo.levelParams == baseLogInfo.levelParams &&
      binderModes logStatement.value == binderModes baseLogInfo.type do
    throwError "The readable base no longer proves the original logarithmic theorem"

  let needs := [(baseLog, [baseComplex, baseTransport]),
    (teachingCut, [teachingScalar, baseLog]),
    (teachingEndpoint, [teachingCut, teachingBudget, teachingScale,
      ``ArithmeticResults.log_discr_le_of_generator_house,
      ``ArithmeticResults.PolynomialGrowth3.log_mahler_le_root_height_bound])]
  for (name, dependencies) in needs do
    if let .error message := requireProofUses env name dependencies then
      throwError "{message}"

  let allowedAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let audited := (originalPairs.flatMap fun (old, readable) => [old, readable]) ++
    [oldLog, baseLog, baseComplex, baseTransport, teachingCut, teachingScale]
  for declaration in audited.eraseDups do
    let axioms ← collectAxioms declaration
    let unexpected := axioms.filter (fun axiomName => !(allowedAxioms.contains axiomName))
    unless unexpected.isEmpty do
      throwError "Unexpected axioms in {declaration}: {unexpected}"

  let roots := (originalPairs.map fun (_, adapted) => (adapted, [])) ++ [(baseLog, []), (teachingCut, [])]
  match originalPath env oldLogIndex oldBalanceIndex roots {} with
  | .error message => throwError "{message}"
  | .ok (some path) => throwError "The teaching proof uses an original proof module: {path}"
  | .ok none => logInfo "Five exact Edition types; readable P.M74247 proof chain audited; original modules isolated."

end
end MahlerHeightBalanceReplay
