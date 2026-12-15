module

import Mathlib.Analysis.Analytic.OfScalars
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Complex.Periodic
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Analysis.Complex.UpperHalfPlane.Exp
import Mathlib.Analysis.Complex.UpperHalfPlane.Manifold
import all P.Consequences.P.PowerSeriesUniquenessAndQExpansion
import all Notes.CuspPowerSeries.Proof
meta import Lean

open Lean

namespace CuspPowerSeriesReplay

set_option smartUnfolding false in
example : (type_of% @ArithmeticResults.has_fpower_series_of_summable) =
    (type_of% @CuspPowerSeriesTeaching.powerSeriesOnDisk) := rfl

set_option smartUnfolding false in
example : (type_of% @ArithmeticResults.iterated_deriv_tsum_pow_zero) =
    (type_of% @CuspPowerSeriesTeaching.derivativeOfPowerSumAtZero) := rfl

set_option smartUnfolding false in
example : (type_of% @ArithmeticResults.analytic_at_zero_of_summable) =
    (type_of% @CuspPowerSeriesTeaching.powerSumAnalyticAtZero) := rfl

set_option smartUnfolding false in
example : (type_of% @ArithmeticResults.summable_mul_zero_pow) =
    (type_of% @CuspPowerSeriesTeaching.powerSumSummableAtZero) := rfl

set_option smartUnfolding false in
example : (type_of% @ArithmeticResults.coeff_eq_of_has_sum_punctured_ball) =
    (type_of% @CuspPowerSeriesTeaching.coefficientsAgreeOnPuncturedDisk) := rfl

set_option smartUnfolding false in
example : (type_of% @ArithmeticResults.has_sum_qexp_of_eventually) =
    (type_of% @CuspPowerSeriesTeaching.cuspExpansionAtEveryHeight) := rfl

meta section

private def binderModes : Expr → List BinderInfo
  | .forallE _ _ body mode => mode :: binderModes body
  | _ => []

/-- A module imported before the original cannot depend on the original. -/
private partial def originalPath (env : Environment) (original : ModuleIdx)
    (pending : List (Name × List Name)) (seen : NameSet) :
    Except String (Option (List Name)) := do
  match pending with
  | [] => return none
  | (declaration, parents) :: rest =>
    let path := declaration :: parents
    let owner := env.getModuleIdxFor? declaration
    if owner.any (fun idx => idx.toNat == original.toNat) then
      return some path.reverse
    if seen.contains declaration || owner.any (fun idx => decide (idx.toNat < original.toNat)) then
      return ← originalPath env original rest seen
    let some info := env.checked.get.find? declaration
      | throw s!"Missing kernel declaration during proof-use audit: {declaration}"
    if let .axiomInfo _ := info then
      throw s!"Cannot inspect dependency at or after the original module: {declaration}"
    let next := info.getUsedConstantsAsSet.toArray.toList.map (fun dependency => (dependency, path))
    originalPath env original (next ++ rest) (seen.insert declaration)

run_cmd do
  let env := (← getEnv).setExporting false
  let original := `P.Consequences.P.PowerSeriesUniquenessAndQExpansion
  let teaching := `Notes.CuspPowerSeries.Proof
  let some originalIndex := env.getModuleIdx? original
    | throwError "Missing the original cusp power-series module"
  let some teachingIndex := env.getModuleIdx? teaching
    | throwError "Missing the teaching cusp power-series module"
  unless originalIndex.toNat < teachingIndex.toNat do
    throwError "Load the original module before teaching"
  let owns (idx : ModuleIdx) (name : Name) :=
    (env.getModuleIdxFor? name).any (fun owner => owner.toNat == idx.toNat)

  let pairs := [
    (``ArithmeticResults.has_fpower_series_of_summable, ``CuspPowerSeriesTeaching.powerSeriesOnDisk),
    (``ArithmeticResults.iterated_deriv_tsum_pow_zero, ``CuspPowerSeriesTeaching.derivativeOfPowerSumAtZero),
    (``ArithmeticResults.analytic_at_zero_of_summable, ``CuspPowerSeriesTeaching.powerSumAnalyticAtZero),
    (``ArithmeticResults.summable_mul_zero_pow, ``CuspPowerSeriesTeaching.powerSumSummableAtZero),
    (``ArithmeticResults.coeff_eq_of_has_sum_punctured_ball, ``CuspPowerSeriesTeaching.coefficientsAgreeOnPuncturedDisk),
    (``ArithmeticResults.has_sum_qexp_of_eventually, ``CuspPowerSeriesTeaching.cuspExpansionAtEveryHeight)]
  let allowedAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  for (old, readable) in pairs do
    unless owns originalIndex old && owns teachingIndex readable do
      throwError "Wrong source or teaching module for {old} / {readable}"
    let some (.thmInfo a) := env.checked.get.find? old
      | throwError "Missing original theorem: {old}"
    let some (.thmInfo b) := env.checked.get.find? readable
      | throwError "Missing teaching theorem: {readable}"
    unless a.levelParams == b.levelParams && binderModes a.type == binderModes b.type do
      throwError "The original and teaching universes or binder modes differ for {readable}"
    unless a.type.eqv b.type do
      logInfo m!"Structural type comparison differs for {readable}; the kernel equality above is authoritative."
    for declaration in [old, readable] do
      let axioms ← collectAxioms declaration
      unless (axioms.filter (fun axiomName => !(allowedAxioms.contains axiomName))).isEmpty do
        throwError "Unexpected axioms in {declaration}: {axioms}"

  let privateName := mkPrivateNameCore teaching
  let wholeDisk := privateName `CuspPowerSeriesTeaching.summableOnWholeDisk
  let nearPuncture := privateName `CuspPowerSeriesTeaching.agreesNearPuncture
  let liftHeight := privateName `CuspPowerSeriesTeaching.liftAboveHeight
  let powerSeries := ``CuspPowerSeriesTeaching.powerSeriesOnDisk
  let derivative := ``CuspPowerSeriesTeaching.derivativeOfPowerSumAtZero
  let analytic := ``CuspPowerSeriesTeaching.powerSumAnalyticAtZero
  let zero := ``CuspPowerSeriesTeaching.powerSumSummableAtZero
  let unique := ``CuspPowerSeriesTeaching.coefficientsAgreeOnPuncturedDisk
  let propagate := ``CuspPowerSeriesTeaching.cuspExpansionAtEveryHeight
  let inputs := [
    (powerSeries, [``FormalMultilinearSeries.le_radius_of_summable_norm,
      ``FormalMultilinearSeries.hasFPowerSeriesOnBall]),
    (derivative, [powerSeries, ``HasFPowerSeriesOnBall.factorial_smul]),
    (analytic, [powerSeries]),
    (zero, [``hasSum_single]),
    (wholeDisk, [zero]),
    (nearPuncture, [``Metric.ball_mem_nhds]),
    (unique, [powerSeries, wholeDisk, nearPuncture, ``tendsto_nhds_unique,
      ``eventuallyEq_nhds_of_eventuallyEq_nhdsNE, ``FormalMultilinearSeries.ofScalars_series_injective,
      ``HasFPowerSeriesAt.eq_formalMultilinearSeries_of_eventually]),
    (liftHeight, [``Function.Periodic.norm_qParam_lt_iff, ``Function.Periodic.qParam_right_inv]),
    (propagate, [analytic, wholeDisk, nearPuncture, liftHeight, derivative,
      ``eventuallyEq_nhds_of_eventuallyEq_nhdsNE, ``Function.Periodic.cuspFunction_zero_eq_limUnder_nhds_ne,
      ``Function.Periodic.differentiableAt_cuspFunction, ``Complex.hasSum_taylorSeries_on_ball])]
  for (proof, required) in inputs do
    unless owns teachingIndex proof do
      throwError "Wrong teaching module for {proof}"
    let some (.thmInfo info) := env.checked.get.find? proof
      | throwError "Missing teaching proof body: {proof}"
    for premise in required do
      unless info.value.getUsedConstantsAsSet.contains premise do
        throwError "{proof} does not use the intended input {premise}"
  for helper in [wholeDisk, nearPuncture, liftHeight] do
    let axioms ← collectAxioms helper
    unless (axioms.filter (fun axiomName => !(allowedAxioms.contains axiomName))).isEmpty do
      throwError "Unexpected axioms in {helper}: {axioms}"

  let starts := inputs.map fun (proof, _) => (proof, [])
  match originalPath env originalIndex starts {} with
  | .error message => throwError "{message}"
  | .ok (some path) => throwError "The teaching proof uses an original proof module: {path}"
  | .ok none => logInfo "Six exact original types, direct proof uses, and original-module isolation checked."

end
end CuspPowerSeriesReplay
