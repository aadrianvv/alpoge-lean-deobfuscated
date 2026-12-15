module

import P.Arithmetic.H.HomogeneousIdealEliminationStatements
import all P.Arithmetic.L.LiftingResultantZerosToCommonRoots
import all Notes.ResultantCommonRoots.Proof
meta import Lean

namespace ResultantCommonRootsReplay

open Lean
open ArithmeticCore.WeightedCopyFamily.HasJacobianPowerIdentity
open ResultantCommonRootsTeaching

set_option smartUnfolding false in
example : (type_of% @ResultantCommonRootLifting.eval_map_fin_succ_equiv) =
    (type_of% @evalSpecializedFirstVariable) := rfl
set_option smartUnfolding false in
example : (type_of% @ResultantCommonRootLifting.nat_degree_fin_succ_equiv_le) =
    (type_of% @firstVariableDegreeLe) := rfl
set_option smartUnfolding false in
example : (type_of% @ResultantCommonRootLifting.fin_succ_equiv_coeff_top_eq_one) =
    (type_of% @topFirstVariableCoefficientIsOne) := rfl
set_option smartUnfolding false in
example : (type_of% @exists_common_root_of_resultant_zero2) =
    (type_of% @liftResultantZeroToCommonRoot) := rfl

meta section

private def binderModes : Expr → List BinderInfo
  | .forallE _ _ body mode => mode :: binderModes body
  | _ => []

/-- A module imported before the original cannot depend on the original. -/
private partial def originalPath (env : Environment) (source : ModuleIdx)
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
      return ← originalPath env source rest seen
    let some info := env.checked.get.find? declaration
      | throw s!"Missing kernel declaration during proof-use audit: {declaration}"
    if let .axiomInfo _ := info then
      unless [``propext, ``Classical.choice, ``Quot.sound].contains declaration do
        throw s!"Unexpected opaque proof dependency: {declaration}"
    let next := info.getUsedConstantsAsSet.toArray.toList.map (fun dependency => (dependency, path))
    originalPath env source (next ++ rest) (seen.insert declaration)

set_option maxHeartbeats 6000000 in
run_cmd do
  let env := (← getEnv).setExporting false
  let source := `P.Arithmetic.L.LiftingResultantZerosToCommonRoots
  let statements := `P.Arithmetic.H.HomogeneousIdealEliminationStatements
  let teaching := `Notes.ResultantCommonRoots.Proof
  let some sourceIndex := env.getModuleIdx? source | throwError "Missing the original module"
  let some teachingIndex := env.getModuleIdx? teaching | throwError "Missing the teaching module"
  unless sourceIndex.toNat < teachingIndex.toNat do
    throwError "Import the original before the teaching module"
  unless (env.getModuleIdx? statements).any (fun idx => decide (idx.toNat < sourceIndex.toNat)) do
    throwError "The original specification must precede the original proofs"
  let owns (idx : ModuleIdx) (name : Name) :=
    (env.getModuleIdxFor? name).any (fun owner => owner.toNat == idx.toNat)

  let evaluation := ``evalSpecializedFirstVariable
  let degree := ``firstVariableDegreeLe
  let top := ``topFirstVariableCoefficientIsOne
  let endpoint := ``liftResultantZeroToCommonRoot
  let pairs := [
    (``ResultantCommonRootLifting.eval_map_fin_succ_equiv, evaluation),
    (``ResultantCommonRootLifting.nat_degree_fin_succ_equiv_le, degree),
    (``ResultantCommonRootLifting.fin_succ_equiv_coeff_top_eq_one, top),
    (``exists_common_root_of_resultant_zero2, endpoint)]
  let allowedAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  for (old, readable) in pairs do
    unless owns sourceIndex old && owns teachingIndex readable do
      throwError "Wrong source or teaching module for {old} / {readable}"
    let some (.thmInfo a) := env.checked.get.find? old
      | throwError "Missing original theorem: {old}"
    let some (.thmInfo b) := env.checked.get.find? readable
      | throwError "Missing teaching theorem: {readable}"
    unless a.type.eqv b.type && a.levelParams == b.levelParams &&
        binderModes a.type == binderModes b.type do
      throwError "The original and teaching types differ for {readable}"
    for declaration in [old, readable] do
      let used ← collectAxioms declaration
      let extra := used.filter (fun axiomName => !(allowedAxioms.contains axiomName))
      unless extra.isEmpty do
        throwError "Unexpected axioms in {declaration}: {extra}"

  let inputs := [
    (evaluation, [``MvPolynomial.algHom_ext, ``Polynomial.eval_map]),
    (degree, [``MvPolynomial.natDegree_finSuccEquiv, ``MvPolynomial.degreeOf_le_totalDegree]),
    (top, [``MvPolynomial.IsHomogeneous.finSuccEquiv_coeff_isHomogeneous,
      ``MvPolynomial.totalDegree_eq_zero_iff_eq_C]),
    (endpoint, [evaluation, degree, top, ``Polynomial.monic_of_natDegree_le_of_coeff_eq_one,
      ``Polynomial.resultant_map_map, ``Polynomial.resultant_eq_prod_eval, ``Multiset.prod_eq_zero_iff])]
  for (proof, required) in inputs do
    let some (.thmInfo info) := env.checked.get.find? proof
      | throwError "Missing teaching proof body: {proof}"
    let used := info.value.getUsedConstantsAsSet
    for declaration in required do
      unless used.contains declaration do
        throwError "Missing intended proof dependency {declaration} in {proof}"
  match originalPath env sourceIndex (pairs.map fun (_, readable) => (readable, [])) {} with
  | .error message => throwError "{message}"
  | .ok (some path) => throwError "Readable proof uses the original proof module: {path}"
  | .ok none => logInfo "Four exact original types, standard axioms, and the specialization/product proof steps checked."

end
end ResultantCommonRootsReplay
