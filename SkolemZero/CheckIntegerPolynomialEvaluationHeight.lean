import P.Roth.I.IntegerEvaluationHeightBound
import SkolemZero.IntegerPolynomialEvaluationHeight
import Lean

open ArithmeticCore.Roth2.Subspace2
open SkolemZeroTeaching

set_option smartUnfolding false in
example :
    (type_of% @integerPolynomialEvaluationHeight) =
      (type_of% @polynomial_eval_int_height_le) := rfl

open Lean in
run_cmd do
  let readable := ``integerPolynomialEvaluationHeight
  let archived := ``polynomial_eval_int_height_le
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let originalAxioms ← collectAxioms archived
  let readableAxioms ← collectAxioms readable
  unless (originalAxioms.all fun n => allowed.contains n) &&
      (readableAxioms.all fun n => originalAxioms.contains n) &&
      (originalAxioms.all fun n => readableAxioms.contains n) do
    throwError "Axiom mismatch: {originalAxioms}, {readableAxioms}"
  let env ← getEnv
  let some originalModule := env.getModuleIdx? `P.Roth.I.IntegerEvaluationHeightBound
    | throwError "Missing the original P.M97467 Edition module"
  let some teachingModule := env.getModuleIdx? `SkolemZero.IntegerPolynomialEvaluationHeight
    | throwError "Missing the teaching module"
  let mut seen : NameSet := {}
  let mut pending : Array Name := #[readable]
  let mut usedExactNorm := false
  while !pending.isEmpty do
    let name := pending.back!
    pending := pending.pop
    unless seen.contains name do
      seen := seen.insert name
      let owner := env.getModuleIdxFor? name
      if owner == some originalModule then
        throwError "Teaching proof delegates to the original evaluation module via {name}"
      if owner == some teachingModule then
        if name.toString.endsWith ".integerPowersSupNorm" then
          usedExactNorm := true
        if let some info := env.find? name then
          for dep in info.getUsedConstantsAsSet do
            unless seen.contains dep do pending := pending.push dep
  unless usedExactNorm && seen.contains ``form_height_int_linear_comb_le do
    throwError "Missing the exact weight norm or the integer linear-combination bound"
  logInfo "Exact original type and standard axiom set match; the proof uses the exact weight norm."
