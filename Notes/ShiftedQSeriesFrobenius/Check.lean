module

import Mathlib.Algebra.CharP.Quotient
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions
import Mathlib.RingTheory.PowerSeries.Expand
import Mathlib.Tactic.Ring
import P.Consequences.Q.QExpansionShiftAndSummability
import P.Consequences.C.CyclotomicIntegersFrobeniusCongruence
import P.Consequences.H.HeckeDilationQExpansions
import all P.Consequences.F.FrobeniusCongruenceForShiftedQSeries
import all Notes.ShiftedQSeriesFrobenius.Proof
public import Lean.Elab.Command
meta import Lean

open ArithmeticResults
open Lean Elab Command

namespace ShiftedQSeriesFrobeniusReplay

set_option smartUnfolding false in
example : (type_of% @HasQExpansionIn.pow_sub_twist_of_shifted_qexp) =
    (type_of% @ShiftedQSeriesFrobeniusTeaching.powerMinusDilatedTwist) := rfl

meta section

private def originalModule : Name := `P.Consequences.F.FrobeniusCongruenceForShiftedQSeries

-- Resolve the original private name, then elaborate and kernel-check the same
-- full type equality used for the public endpoint. There is no Expr.eqv gate here.
local elab "compare_private_qseries " original:ident " with " teaching:ident : command => do
  let old := mkIdentFrom original (mkPrivateNameCore `P.Consequences.F.FrobeniusCongruenceForShiftedQSeries original.getId)
  elabCommand (← `(set_option smartUnfolding false in
    example : (type_of% @$old:ident) = (type_of% @$teaching:ident) := rfl))

local elab "compare_private_qseries_univ " original:ident " with " teaching:ident
    " at " u:level : command => do
  let old := mkIdentFrom original (mkPrivateNameCore `P.Consequences.F.FrobeniusCongruenceForShiftedQSeries original.getId)
  elabCommand (← `(set_option smartUnfolding false in
    example : (type_of% @$old:ident.{$u:level}) =
      (type_of% @$teaching:ident.{$u:level}) := rfl))

universe v

compare_private_qseries ArithmeticResults.HasShiftedQExpansion2.mul12 with
  ShiftedQSeriesFrobeniusTeaching.shiftedExpansionProduct
compare_private_qseries ArithmeticResults.HasShiftedQExpansion2.pow6 with
  ShiftedQSeriesFrobeniusTeaching.shiftedExpansionPower
compare_private_qseries_univ ArithmeticResults.coeff_pow_prime_sub_mem_span with
  ShiftedQSeriesFrobeniusTeaching.coefficientPowerModPrime at v
compare_private_qseries ArithmeticResults.coe_mem_multiple_subgroup_of_span with
  ShiftedQSeriesFrobeniusTeaching.castIdealMultiple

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
  let some originalIndex := env.getModuleIdx? originalModule
    | throwError "Missing the original q-series proof module"
  for sibling in [`P.Consequences.Q.QExpansionFrobeniusCongruence,
      `P.Consequences.Q.QExpansionFrobeniusCongruencePart2] do
    if (env.getModuleIdx? sibling).isSome then
      throwError "Do not import the sibling edition of the same original proof: {sibling}"
  let teachingModule := `Notes.ShiftedQSeriesFrobenius.Proof
  let some teachingIndex := env.getModuleIdx? teachingModule
    | throwError "Missing the teaching q-series proof module"
  unless originalIndex.toNat < teachingIndex.toNat do
    throwError "Load the original q-series proof module before teaching"
  let owns (idx : ModuleIdx) (name : Name) :=
    (env.getModuleIdxFor? name).any (fun owner => owner.toNat == idx.toNat)

  let retained := [
    (``HasShiftedQExpansion2, `P.Consequences.T.TorsionIsogenyAndExplicitPrimeBounds),
    (``cyclotomicIntegers, `P.Consequences.C.CartanImageHeightBoundStatements),
    (``rootOfUnity, `P.Consequences.F.FrickeFunctionsAndModularJStatements),
    (``heckeAction, `P.Consequences.F.FrickeFunctionsAndModularJStatements),
    (``HasQExpansionIn, `P.Consequences.F.FrickeSeriesAndCoefficientSubgroups),
    (``multipleSubgroup, `P.Consequences.F.FrickeSeriesAndCoefficientSubgroups),
    (``HasShiftedQExpansion2.summable_norm_terms, `P.Consequences.Q.QExpansionShiftAndSummability),
    (``cyclotomic_frobenius_congruence, `P.Consequences.C.CyclotomicIntegersFrobeniusCongruence),
    (``HasShiftedQExpansion2.hecke_action_none, `P.Consequences.H.HeckeDilationQExpansions)]
  for (declaration, expectedModule) in retained do
    let some owner := env.getModuleIdx? expectedModule
      | throwError "Missing retained input module {expectedModule}"
    unless owner.toNat < originalIndex.toNat && owns owner declaration do
      throwError "Wrong source or import order for retained input {declaration}"

  let product := ``ShiftedQSeriesFrobeniusTeaching.shiftedExpansionProduct
  let power := ``ShiftedQSeriesFrobeniusTeaching.shiftedExpansionPower
  let coefficient := ``ShiftedQSeriesFrobeniusTeaching.coefficientPowerModPrime
  let castMultiple := ``ShiftedQSeriesFrobeniusTeaching.castIdealMultiple
  let endpoint := ``ShiftedQSeriesFrobeniusTeaching.powerMinusDilatedTwist
  let privateName := mkPrivateNameCore originalModule
  let pairs := [
    (privateName `ArithmeticResults.HasShiftedQExpansion2.mul12, product),
    (privateName `ArithmeticResults.HasShiftedQExpansion2.pow6, power),
    (privateName `ArithmeticResults.coeff_pow_prime_sub_mem_span, coefficient),
    (privateName `ArithmeticResults.coe_mem_multiple_subgroup_of_span, castMultiple),
    (``HasQExpansionIn.pow_sub_twist_of_shifted_qexp, endpoint)]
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

  let inputs := [
    (product, [``HasShiftedQExpansion2.summable_norm_terms,
      ``tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm]),
    (power, [product]),
    (coefficient, [``CharP.quotient, ``PowerSeries.map_frobenius_expand, ``PowerSeries.coeff_expand]),
    (castMultiple, [``Ideal.mem_span_singleton']),
    (endpoint, [power, coefficient, castMultiple, ``cyclotomic_frobenius_congruence,
      ``HasShiftedQExpansion2.hecke_action_none])]
  for (proof, required) in inputs do
    let some (.thmInfo info) := env.checked.get.find? proof
      | throwError "Missing teaching proof body: {proof}"
    for premise in required do
      unless info.value.getUsedConstantsAsSet.contains premise do
        throwError "{proof} does not use the intended input {premise}"

  let starts := pairs.map fun (_, readable) => (readable, [])
  match originalPath env originalIndex starts {} with
  | .error message => throwError "{message}"
  | .ok (some path) => throwError "The teaching proof uses an original proof module: {path}"
  | .ok none =>
    logInfo "Five exact original types, retained inputs, direct proof uses, and original-module isolation checked."

end
end ShiftedQSeriesFrobeniusReplay
