module

import all P.Consequences.N.NumberFieldHeightExtensionFormula
import all Notes.NumberFieldHeightExtension.Proof
meta import Lean

namespace NumberFieldHeightExtensionReplay

open Lean
meta section

private def binderModes : Expr → List BinderInfo
  | .forallE _ _ body mode => mode :: binderModes body
  | _ => []

/-- A module imported before the original cannot depend on the original. -/
private partial def oldModulePath (env : Environment) (source : ModuleIdx)
    (pending : List (Name × List Name)) (seen : NameSet) :
    Except String (Option (List Name)) := do
  match pending with
  | [] => return none
  | (declaration, parents) :: rest =>
    let path := declaration :: parents
    let owner := env.getModuleIdxFor? declaration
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
  let source := `P.Consequences.N.NumberFieldHeightExtensionFormula
  let teaching := `Notes.NumberFieldHeightExtension.Proof
  let some sourceIndex := env.getModuleIdx? source | throwError "Missing the original module"
  let some teachingIndex := env.getModuleIdx? teaching | throwError "Missing the teaching module"
  unless sourceIndex.toNat < teachingIndex.toNat do
    throwError "Import the original before the teaching module"

  let restriction := mkPrivateNameCore teaching `NumberFieldHeightExtensionTeaching.liesOverRestriction
  let multiplicity := mkPrivateNameCore teaching `NumberFieldHeightExtensionTeaching.multiplicityOverPlace
  let archProduct := mkPrivateNameCore teaching `NumberFieldHeightExtensionTeaching.groupArchimedeanProduct
  let integralHeight := mkPrivateNameCore teaching `NumberFieldHeightExtensionTeaching.multiplicativeHeightOfIntegralTuple
  let endpoint := ``NumberFieldHeightExtensionTeaching.logarithmicHeightScalesInExtension
  let pairs := [
    (mkPrivateNameCore source `ArithmeticResults.LogCotangent2.CoefficientHeightReduction.lies_over_comap, restriction),
    (mkPrivateNameCore source `ArithmeticResults.LogCotangent2.CoefficientHeightReduction.sum_mult_over_comap, multiplicity),
    (mkPrivateNameCore source `ArithmeticResults.LogCotangent2.CoefficientHeightReduction.prod_infinite_place_comap_pow_mult, archProduct),
    (mkPrivateNameCore source `ArithmeticResults.LogCotangent2.CoefficientHeightReduction.mul_height_map_integers, integralHeight),
    (``ArithmeticResults.LogCotangent2.CoefficientHeightReduction.log_height_algebra_map, endpoint)]
  let allowedAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  for (old, readable) in pairs do
    unless (env.getModuleIdxFor? old).any (fun idx => idx.toNat == sourceIndex.toNat) do
      throwError "Wrong source module for {old}"
    unless (env.getModuleIdxFor? readable).any (fun idx => idx.toNat == teachingIndex.toNat) do
      throwError "Wrong teaching module for {readable}"
    let some (.thmInfo a) := env.checked.get.find? old
      | throwError "Missing original proof: {old}"
    let some (.thmInfo b) := env.checked.get.find? readable
      | throwError "Missing teaching proof: {readable}"
    unless a.type.eqv b.type && a.levelParams == b.levelParams &&
        binderModes a.type == binderModes b.type do
      throwError "The original and teaching types differ for {readable}"
    for declaration in [old, readable] do
      let axioms ← collectAxioms declaration
      let unexpected := axioms.filter (fun axiomName => !(allowedAxioms.contains axiomName))
      unless unexpected.isEmpty do
        throwError "Unexpected axioms in {declaration}: {unexpected}"

  let inputs := [(endpoint, [integralHeight, ``Height.mulHeight_smul_eq_mulHeight, ``Real.log_pow]),
    (integralHeight, [archProduct, ``Ideal.absNorm_algebraMap,
      ``NumberField.absNorm_mul_finprod_finitePlace_eq_one]),
    (archProduct, [multiplicity]), (multiplicity, [restriction])]
  for (proof, required) in inputs do
    let some (.thmInfo info) := env.checked.get.find? proof
      | throwError "Missing teaching proof body: {proof}"
    let dependencies := info.value.getUsedConstantsAsSet
    for declaration in required do
      unless dependencies.contains declaration do
        throwError "{proof} does not use the intended input {declaration}"
  let roots := pairs.map fun (_, readable) => (readable, [])
  match oldModulePath env sourceIndex roots {} with
  | .error message => throwError "{message}"
  | .ok (some path) => throwError "The teaching proof uses the original proof module: {path}"
  | .ok none => logInfo "Five exact original types; standard axioms; original proof module isolated."

end
end NumberFieldHeightExtensionReplay
