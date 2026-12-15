module

import Mathlib.Analysis.Calculus.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import all P.Zeta.F.FiniteEulerProductAnalyticProperties
import all Notes.FiniteEulerCorrection.Proof
meta import Lean

namespace FiniteEulerCorrectionReplay

open Lean
open ZetaTheory.LocalFactors.CharacterMap
open FiniteEulerCorrectionTeaching

meta section

private def binderModes : Expr → List BinderInfo
  | .forallE _ _ body mode => mode :: binderModes body
  | _ => []

/-- Replace only the original product constant, whose full type and body are checked below. -/
private def renameProduct (old readable : Name) (expression : Expr) : Expr :=
  expression.replace fun
    | .const name levels => if name == old then some (.const readable levels) else none
    | _ => none

/-- Locate a differing pair for diagnostics only; equality is decided by the kernel. -/
private partial def firstShapeDifference (left right : Expr) : Expr × Expr :=
  match left, right with
  | .app lf la, .app rf ra =>
    if lf.eqv rf then firstShapeDifference la ra else firstShapeDifference lf rf
  | .forallE _ lt lb lm, .forallE _ rt rb rm =>
    if lm != rm then (left, right)
    else if lt.eqv rt then firstShapeDifference lb rb else firstShapeDifference lt rt
  | .lam _ lt lb lm, .lam _ rt rb rm =>
    if lm != rm then (left, right)
    else if lt.eqv rt then firstShapeDifference lb rb else firstShapeDifference lt rt
  | _, _ => (left, right)

/-- Audit proof dependencies until their owning modules predate the original. -/
private partial def auditedInputs (env : Environment) (source : ModuleIdx)
    (pending : List (Name × List Name)) (seen : NameSet) : Except String NameSet := do
  match pending with
  | [] => return seen
  | (declaration, parents) :: rest =>
    let path := declaration :: parents
    let owner := env.getModuleIdxFor? declaration
    if owner.any (fun idx => idx.toNat == source.toNat) then
      throw s!"The teaching proof uses the original module: {path.reverse}"
    if seen.contains declaration then
      return ← auditedInputs env source rest seen
    let visited := seen.insert declaration
    if owner.any (fun idx => decide (idx.toNat < source.toNat)) then
      return ← auditedInputs env source rest visited
    let some info := env.checked.get.find? declaration
      | throw s!"Missing kernel declaration during proof audit: {declaration}"
    if let .axiomInfo _ := info then
      throw s!"Cannot inspect dependency at or after the original module: {declaration}"
    let next := info.getUsedConstantsAsSet.toArray.toList.map (fun dependency => (dependency, path))
    auditedInputs env source (next ++ rest) visited

run_cmd do
  let env := (← getEnv).setExporting false
  let originalModule := `P.Zeta.F.FiniteEulerProductAnalyticProperties
  let teachingModule := `Notes.FiniteEulerCorrection.Proof
  let some sourceIndex := env.getModuleIdx? originalModule | throwError "Missing the original module"
  let some teachingIndex := env.getModuleIdx? teachingModule | throwError "Missing the teaching module"
  unless sourceIndex.toNat < teachingIndex.toNat do
    throwError "Import the original before the teaching module"

  let originalProduct := ``finiteEulerProd
  let readableProduct := ``correctionProduct
  let some (.defnInfo a) := env.checked.get.find? originalProduct
    | throwError "Missing the original Euler product definition"
  let some (.defnInfo b) := env.checked.get.find? readableProduct
    | throwError "Missing the teaching Euler product definition"
  unless a.type.eqv b.type && a.value.eqv b.value &&
      a.levelParams == b.levelParams && binderModes a.type == binderModes b.type do
    throwError "The new Euler product definition differs from the original"

  let publicTheorems := [(``finiteEulerProd_differentiable, ``correctionDifferentiable),
    (``finiteEulerProd_ne_zero, ``correctionNonzero),
    (``finiteEulerProd_bounded_re_nonneg, ``correctionBounded),
    (``finiteEulerProd_lower_bound_re_ge_two, ``correctionBoundedBelow),
    (``hasSum_logDeriv_finiteEulerProd, ``correctionLogDerivativeHasSum)]
  let privateTheoremNames := [(`ZetaTheory.LocalFactors.CharacterMap.norm_mul_cpow_neg_le, `FiniteEulerCorrectionTeaching.perturbationNormBound),
    (`ZetaTheory.LocalFactors.CharacterMap.rpow_neg_lt_one, `FiniteEulerCorrectionTeaching.decayStrictlyBelowOne),
    (`ZetaTheory.LocalFactors.CharacterMap.rpow_neg_le_quarter, `FiniteEulerCorrectionTeaching.decayAtMostQuarter),
    (`ZetaTheory.LocalFactors.CharacterMap.euler_factor_ne_zero, `FiniteEulerCorrectionTeaching.factorNonzero)]
  let helpers := privateTheoremNames.map (fun (a, b) =>
    (mkPrivateNameCore originalModule a, mkPrivateNameCore teachingModule b))
  let theoremPairs := publicTheorems ++ helpers
  for (old, readable) in theoremPairs do
    let some (.thmInfo a) := env.checked.get.find? old
      | throwError "Missing original theorem: {old}"
    let some (.thmInfo b) := env.checked.get.find? readable
      | throwError "Missing teaching theorem: {readable}"
    unless a.levelParams == b.levelParams && binderModes a.type == binderModes b.type do
      throwError "The original and teaching declaration binders differ for {readable}"
    let expected := renameProduct originalProduct readableProduct a.type
    match Lean.Kernel.isDefEq env {} expected b.type with
    | .ok true =>
      unless expected.eqv b.type do
        let (left, right) := firstShapeDifference expected b.type
        logInfo "Kernel-equal types for {readable}; first shape difference: {reprStr left} vs {reprStr right}"
    | _ =>
      throwError "The original and teaching types are not judgmentally equal for {readable}.\n\
        Original after the checked product rename: {expected}\nTeaching type: {b.type}"

  let allowedAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let pairs := (originalProduct, readableProduct) :: theoremPairs
  for (old, readable) in pairs do
    unless (env.getModuleIdxFor? old).any (fun idx => idx.toNat == sourceIndex.toNat) do
      throwError "Wrong source module for {old}"
    unless (env.getModuleIdxFor? readable).any (fun idx => idx.toNat == teachingIndex.toNat) do
      throwError "Wrong teaching module for {readable}"
    for declaration in [old, readable] do
      let extra := (← collectAxioms declaration).filter (fun n => !(allowedAxioms.contains n))
      unless extra.isEmpty do throwError "Unexpected axioms in {declaration}: {extra}"

  let some (.thmInfo result) := env.checked.get.find? ``correctionLogDerivativeHasSum
    | throwError "Missing the teaching logarithmic derivative proof"
  let direct := result.value.getUsedConstantsAsSet.toArray
  for step in [`FiniteEulerCorrectionTeaching.correctionLogDerivative,
      `FiniteEulerCorrectionTeaching.factorSeries, `FiniteEulerCorrectionTeaching.hasSumOfFiniteFibres] do
    unless direct.any (fun d => (privateToUserName? d).getD d == step) do
      throwError "The series theorem does not use {step}"
  let roots := pairs.map (fun (_, readable) => (readable, []))
  let inputs ← match auditedInputs env sourceIndex roots {} with
    | .error message => throwError "{message}"
    | .ok inputs => pure inputs
  for step in [``logDeriv_prod, ``hasSum_geometric_of_norm_lt_one, ``summable_prod_of_nonneg,
      ``Summable.tsum_prod, ``norm_sub_norm_le] do
    unless inputs.contains step do throwError "The checked proofs do not use {step}"
  logInfo "One exact definition, nine exact theorem types, and genuine product/geometric/Fubini proof inputs."

end

end FiniteEulerCorrectionReplay
