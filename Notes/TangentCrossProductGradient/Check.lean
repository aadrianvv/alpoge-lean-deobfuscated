import P.Arithmetic.T.TangentCrossProductGradientPlaneCurve
import Notes.TangentCrossProductGradient.Proof
import Lean

namespace TangentGradientReplay

open Lean MvPolynomial ArithmeticCore.WeightedCopyFamily
open ArithmeticCore.WeightedCopyFamily.ProjectiveLineIndex
open TangentGradientTeaching

set_option smartUnfolding false in
example : (type_of% @TangentCrossProductGradient.cross_product_eq_smul_of_orthogonal) =
    (type_of% @crossProductIsNonzeroNormalMultiple) := rfl

set_option smartUnfolding false in
example : (type_of% @TangentCrossProductGradient.gradient_ne_zero_of_log_smooth) =
    (type_of% @gradientNonzeroAtLogSmoothPoint) := rfl

set_option smartUnfolding false in
example : (type_of% @TangentCrossProductGradient.gradient_dot_point_eq_zero) =
    (type_of% @gradientOrthogonalToPoint) := rfl

set_option smartUnfolding false in
example : (type_of% @TangentCrossProductGradient.gradient_dot_tangent_eq_zero2) =
    (type_of% @gradientOrthogonalToTangent) := rfl

set_option smartUnfolding false in
example : (type_of% @tangent_cross_product_gradient) =
    (type_of% @tangentCrossProductIsGradientMultiple) := rfl

meta section

private def binderModes : Expr → List BinderInfo
  | .forallE _ _ body mode => mode :: binderModes body
  | _ => []

/-- Reject any proof-body dependence on the original module, not only the old endpoints. -/
private partial def proofInputs (env : Environment) (original : ModuleIdx)
    (pending : List (Name × List Name)) (seen : NameSet) : Except String NameSet := do
  match pending with
  | [] => return seen
  | (declaration, parents) :: rest =>
    let path := declaration :: parents
    let owner := env.getModuleIdxFor? declaration
    if owner.any (fun idx => idx.toNat == original.toNat) then
      throw s!"Teaching proof uses the original module: {path.reverse}"
    if seen.contains declaration then
      return ← proofInputs env original rest seen
    let visited := seen.insert declaration
    -- Modules loaded before the original could not have imported it.
    if owner.any (fun idx => decide (idx.toNat < original.toNat)) then
      return ← proofInputs env original rest visited
    let some info := env.checked.get.find? declaration
      | throw s!"Missing kernel declaration during proof audit: {declaration}"
    if let .axiomInfo _ := info then
      throw s!"Cannot inspect dependency at or after the original: {declaration}"
    let next := info.getUsedConstantsAsSet.toArray.toList.map (fun d => (d, path))
    proofInputs env original (next ++ rest) visited

run_cmd do
  let env := (← getEnv).setExporting false
  let original := `P.Arithmetic.T.TangentCrossProductGradientPlaneCurve
  let teaching := `Notes.TangentCrossProductGradient.Proof
  let some originalIdx := env.getModuleIdx? original | throwError "Missing the original module"
  let some teachingIdx := env.getModuleIdx? teaching | throwError "Missing the teaching module"
  unless originalIdx.toNat < teachingIdx.toNat do
    throwError "Load the original module before the teaching module"
  let retainedOwners := [
    (``IsTangentVector, `P.Arithmetic.L.LogarithmicTangentHeightStatements),
    (``logSmoothPlaneCurve, `P.Arithmetic.L.LogarithmicTangentHeightStatements),
    (``TangentCrossProductGradient, `P.Arithmetic.P.PlaneCurveShearStatements)]
  for (definition, owner) in retainedOwners do
    let some idx := env.getModuleIdx? owner | throwError "Missing retained module {owner}"
    unless (env.getModuleIdxFor? definition).any (fun actual => actual.toNat == idx.toNat) do
      throwError "Wrong retained owner for {definition}"
  let pairs := [
    (``TangentCrossProductGradient.cross_product_eq_smul_of_orthogonal,
      ``crossProductIsNonzeroNormalMultiple),
    (``TangentCrossProductGradient.gradient_ne_zero_of_log_smooth,
      ``gradientNonzeroAtLogSmoothPoint),
    (``TangentCrossProductGradient.gradient_dot_point_eq_zero,
      ``gradientOrthogonalToPoint),
    (``TangentCrossProductGradient.gradient_dot_tangent_eq_zero2,
      ``gradientOrthogonalToTangent),
    (``tangent_cross_product_gradient,
      ``tangentCrossProductIsGradientMultiple)]
  let allowedAxioms := [``propext, ``Classical.choice, ``Quot.sound]
  for (old, readable) in pairs do
    unless (env.getModuleIdxFor? old).any (fun idx => idx.toNat == originalIdx.toNat) do
      throwError "Wrong original owner for {old}"
    unless (env.getModuleIdxFor? readable).any (fun idx => idx.toNat == teachingIdx.toNat) do
      throwError "Wrong teaching owner for {readable}"
    let some (.thmInfo a) := env.checked.get.find? old
      | throwError "Missing original theorem: {old}"
    let some (.thmInfo b) := env.checked.get.find? readable
      | throwError "Missing teaching theorem: {readable}"
    unless a.levelParams == b.levelParams && binderModes a.type == binderModes b.type do
      throwError "The original and teaching binder modes or universe parameters differ for {readable}"
    for d in [old, readable] do
      let extra := (← collectAxioms d).filter (fun n => !(allowedAxioms.contains n))
      unless extra.isEmpty do throwError "Unexpected axioms in {d}: {extra}"

  let directProofRequirements := [
    (``crossProductIsNonzeroNormalMultiple, [`TangentGradientTeaching.matchingCoordinateProducts,
      ``cross_cross_eq_smul_sub_smul', ``crossProduct_ne_zero_iff_linearIndependent]),
    (``gradientNonzeroAtLogSmoothPoint, [``MvPolynomial.aeval_algebraMap_apply]),
    (``gradientOrthogonalToPoint, [``MvPolynomial.IsHomogeneous.sum_X_mul_pderiv]),
    (``tangentCrossProductIsGradientMultiple, [``crossProductIsNonzeroNormalMultiple,
      ``gradientNonzeroAtLogSmoothPoint, ``gradientOrthogonalToPoint, ``gradientOrthogonalToTangent])]
  for (declaration, needed) in directProofRequirements do
    let some (.thmInfo result) := env.checked.get.find? declaration
      | throwError "Missing teaching proof: {declaration}"
    let used := result.value.getUsedConstantsAsSet.toArray.map (fun n => (privateToUserName? n).getD n)
    for step in needed do
      unless used.contains step do throwError "Proof {declaration} does not use {step}"
  let roots := pairs.map (fun (_, readable) => (readable, []))
  match proofInputs env originalIdx roots {} with
  | .error msg => throwError "{msg}"
  | .ok _ => logInfo "Five exact original theorem interfaces; pivot, Euler, and tangency checked; no old proof module."

end

end TangentGradientReplay
