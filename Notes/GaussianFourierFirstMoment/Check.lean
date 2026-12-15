import P.Analytic.O.OneDimGaussianFourier
import Notes.GaussianFourierFirstMoment.Proof
import Lean

namespace GaussianFourierFirstMomentReplay

set_option smartUnfolding false in
example : (type_of% @Deduction2.HeckeAnalysis.FourierTransform2.integrable_gaussian_phase) =
    (type_of% @GaussianFourierFirstMomentTeaching.integrableGaussianPhase) := rfl

set_option smartUnfolding false in
example : (type_of% @Deduction2.HeckeAnalysis.FourierTransform2.integral_gaussian_phase) =
    (type_of% @GaussianFourierFirstMomentTeaching.integralGaussianPhase) := rfl

set_option smartUnfolding false in
example : (type_of% @Deduction2.HeckeAnalysis.FourierTransform2.integrable_mul_gaussian_phase) =
    (type_of% @GaussianFourierFirstMomentTeaching.integrableTimesGaussianPhase) := rfl

set_option smartUnfolding false in
example : (type_of% @Deduction2.HeckeAnalysis.FourierTransform2.integral_mul_gaussian_phase) =
    (type_of% @GaussianFourierFirstMomentTeaching.integralTimesGaussianPhase) := rfl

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
  let source := `P.Analytic.O.OneDimGaussianFourier
  let teaching := `Notes.GaussianFourierFirstMoment.Proof
  let some sourceIndex := env.getModuleIdx? source | throwError "Missing the original module"
  let some teachingIndex := env.getModuleIdx? teaching | throwError "Missing the teaching module"
  unless sourceIndex.toNat < teachingIndex.toNat do
    throwError "Import the original before the teaching module"
  let integrableBase := ``GaussianFourierFirstMomentTeaching.integrableGaussianPhase
  let baseValue := ``GaussianFourierFirstMomentTeaching.integralGaussianPhase
  let integrableMoment := ``GaussianFourierFirstMomentTeaching.integrableTimesGaussianPhase
  let momentValue := ``GaussianFourierFirstMomentTeaching.integralTimesGaussianPhase
  let pairs := [
    (``Deduction2.HeckeAnalysis.FourierTransform2.integrable_gaussian_phase, integrableBase),
    (``Deduction2.HeckeAnalysis.FourierTransform2.integral_gaussian_phase, baseValue),
    (``Deduction2.HeckeAnalysis.FourierTransform2.integrable_mul_gaussian_phase, integrableMoment),
    (``Deduction2.HeckeAnalysis.FourierTransform2.integral_mul_gaussian_phase, momentValue)]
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
    unless a.levelParams == b.levelParams && binderModes a.type == binderModes b.type do
      throwError "The original and teaching declaration binders differ for {readable}"
    for declaration in [old, readable] do
      let axioms ← collectAxioms declaration
      let unexpected := axioms.filter (fun axiomName => !(allowedAxioms.contains axiomName))
      unless unexpected.isEmpty do
        throwError "Unexpected axioms in {declaration}: {unexpected}"

  for (readable, required) in [(integrableBase, [``integrable_cexp_quadratic]),
      (baseValue, [``integral_cexp_quadratic]),
      (integrableMoment, [``integrable_mul_cexp_neg_mul_sq]),
      (momentValue, [integrableBase, baseValue, integrableMoment,
        `GaussianFourierFirstMomentTeaching.firstMomentFromDerivative])] do
    let some (.thmInfo info) := env.checked.get.find? readable
      | throwError "Missing teaching body: {readable}"
    let used := info.value.getUsedConstantsAsSet.toArray
    for name in required do
      unless used.any (fun n => (privateToUserName? n).getD n == name) do
        throwError "The teaching proof does not use {name}"
    if readable == momentValue then
      let some momentStep := used.find? (fun n =>
          privateToUserName? n == some `GaussianFourierFirstMomentTeaching.firstMomentFromDerivative)
        | throwError "Missing the private derivative step"
      let some (.thmInfo momentProof) := env.checked.get.find? momentStep
        | throwError "Missing the derivative step body"
      unless momentProof.value.getUsedConstantsAsSet.contains ``MeasureTheory.integral_eq_zero_of_hasDerivAt_of_integrable do
        throwError "The derivative step does not use the whole-line integral identity"
  match oldModulePath env sourceIndex (pairs.map fun (_, readable) => (readable, [])) {} with
  | .error message => throwError "{message}"
  | .ok (some path) => throwError "The teaching proof uses the original proof module: {path}"
  | .ok none => logInfo "Four exact Gaussian types; actual moment and derivative steps checked; original proof module isolated."

end
end GaussianFourierFirstMomentReplay
