module
import all P.Consequences.D.DiscriminantBoundFromMahlerMeasure
import all Notes.MahlerDiscriminant.Proof
import all Notes.MahlerDiscriminant.IntegerLogBound
meta import Lean

namespace MahlerIntegerLogReplay

open Lean
meta section

private def binderModes : Expr → List BinderInfo
  | .forallE _ _ body mode => mode :: binderModes body
  | _ => []

/-- A module earlier than the source cannot depend on the source. -/
private partial def oldModulePath (env : Environment) (source : ModuleIdx)
    (pending : List (Name × List Name)) (seen : NameSet) :
    Except String (Option (List Name)) := do
  match pending with
  | [] => return none
  | (declaration, parents) :: rest =>
    let owner := env.getModuleIdxFor? declaration
    let path := declaration :: parents
    if owner.any (fun idx => idx.toNat == source.toNat) then
      return some path.reverse
    if seen.contains declaration || owner.any (fun idx => decide (idx.toNat < source.toNat)) then
      return ← oldModulePath env source rest seen
    let some info := env.checked.get.find? declaration
      | throw s!"Missing kernel declaration during proof-use audit: {declaration}"
    if let .axiomInfo _ := info then
      throw s!"Cannot inspect dependency at or after the original module: {declaration}"
    let next := info.getUsedConstantsAsSet.toArray.toList.map (fun dependency => (dependency, path))
    oldModulePath env source (next ++ rest) (seen.insert declaration)

run_cmd do
  let env := (← getEnv).setExporting false
  let source := `P.Consequences.D.DiscriminantBoundFromMahlerMeasure
  let core := `Notes.MahlerDiscriminant.Proof
  let adapted := `Notes.MahlerDiscriminant.IntegerLogBound
  let some sourceIndex := env.getModuleIdx? source | throwError "Missing the original module"
  let some coreIndex := env.getModuleIdx? core | throwError "Missing the teaching complex bound module"
  let some adaptedIndex := env.getModuleIdx? adapted | throwError "Missing the teaching log bound module"
  unless sourceIndex.toNat < coreIndex.toNat && coreIndex.toNat < adaptedIndex.toNat do
    throwError "Import the source, then the teaching core, then the teaching log bound"
  -- Project 05 · P.M95185 · lines 48–51 · w827589
  let logBoundAlias := ``ArithmeticResults.PolynomialGrowth3.LogDiscrMahlerBound
  let some (.defnInfo statement) := env.checked.get.find? logBoundAlias
    | throwError "Missing the original statement definition"
  -- Project 05 · P.M74247 · lines 89–103 · w240948
  let originalTransport :=
    mkPrivateNameCore source `ArithmeticResults.PolynomialGrowth3.discr_map_intCast_complex
  let teachingTransport :=
    mkPrivateNameCore adapted `MahlerDiscriminantTeaching.discriminantIntCastToComplex
  -- Project 05 · P.M74247 · lines 105–128 · w603515
  let originalLog := ``ArithmeticResults.PolynomialGrowth3.log_discr_le_mahler_bound
  let teachingLog := ``MahlerDiscriminantTeaching.integerLogDiscriminantLeMahler
  let teachingComplex := ``MahlerDiscriminantTeaching.normDiscriminantLeMahlerPower
  unless (env.getModuleIdxFor? teachingComplex).any (fun idx => idx.toNat == coreIndex.toNat) do
    throwError "Wrong teaching module for the complex estimate"
  let pairs := [(originalTransport, teachingTransport), (originalLog, teachingLog)]
  let allowedAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  for (original, teaching) in pairs do
    unless (env.getModuleIdxFor? original).any (fun idx => idx.toNat == sourceIndex.toNat) do
      throwError "Wrong source module for {original}"
    unless (env.getModuleIdxFor? teaching).any (fun idx => idx.toNat == adaptedIndex.toNat) do
      throwError "Wrong teaching module for {teaching}"
    let some (.thmInfo a) := env.checked.get.find? original
      | throwError "Missing original proof body: {original}"
    let some (.thmInfo b) := env.checked.get.find? teaching
      | throwError "Missing teaching proof body: {teaching}"
    let originalType ← if original == originalLog then do
      unless a.type.isConstOf logBoundAlias do throwError "The original public statement changed"
      pure statement.value
    else
      pure a.type
    -- The expanded log alias contains compiler-lifted proofs for real numerals.
    -- Definitional equality accounts for proof irrelevance in that one statement.
    let typeMatches ← if original == originalLog then
      Lean.Elab.Command.liftTermElabM do
        Lean.Meta.isDefEq originalType b.type
    else
      pure (originalType.eqv b.type)
    unless a.levelParams == b.levelParams && typeMatches &&
        binderModes originalType == binderModes b.type do
      throwError "The original and teaching types differ for {teaching}"
    if teaching == teachingLog then
      let uses := (.thmInfo b : ConstantInfo).getUsedConstantsAsSet
      unless uses.contains teachingTransport && uses.contains teachingComplex do
        throwError "The logarithmic proof bypasses the new transport or complex estimate"
    for declaration in [original, teaching] do
      let axioms ← collectAxioms declaration
      let unexpected := axioms.filter (fun axiomName => !(allowedAxioms.contains axiomName))
      unless unexpected.isEmpty do
        throwError "Unexpected axioms in {declaration}: {unexpected}"
      logInfo m!"Checked {declaration}; axioms: {axioms}"
  let roots := pairs.map fun (_, teaching) => (teaching, [])
  match oldModulePath env sourceIndex roots {} with
  | .error message => throwError "{message}"
  | .ok (some path) => throwError "The teaching proof uses an original proof module: {path}"
  | .ok none => logInfo "Two exact original types; no teaching proof depends on the original proof module."

end
end MahlerIntegerLogReplay
