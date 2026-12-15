import P.Arithmetic.B.BinaryEliminationAndFiniteIntersections
import Notes.BinaryCurveElimination.Proof
import Lean

open ArithmeticCore.Deduction2.BinaryValues2.RationalCurveParam.PolynomialParametrization2
open BinaryCurveElimination

set_option smartUnfolding false in
example :
    (type_of% @existsCoefficientBezout) = (type_of% @exists_bezout_constant_polynomial) := rfl
set_option smartUnfolding false in
example :
    (type_of% @existsFirstAxisBezout) = (type_of% @exists_bezout_first_variable) := rfl
set_option smartUnfolding false in
example :
    (type_of% @existsSecondAxisBezout) = (type_of% @exists_bezout_second_variable) := rfl
set_option smartUnfolding false in
example :
    (type_of% @dividesOfCommonParametrization) = (type_of% @dvd_of_common_parametrization) := rfl
set_option smartUnfolding false in
example :
    (type_of% @finiteCommonIntegerZeros) = (type_of% @finite_common_integer_zeros) := rfl

namespace BinaryCurveElimination.Check

open Lean Elab Command

private def audit (target : Name) (required : List Name) (oldModules : List ModuleIdx) :
    CommandElabM Unit := do
  let env ← getEnv
  let oldNamespace := `ArithmeticCore.Deduction2.BinaryValues2
  let mut seen : NameSet := {}
  let mut reached : NameSet := {}
  let mut pending : Array Name := #[target]
  while !pending.isEmpty do
    let declaration := pending.back!
    pending := pending.pop
    unless seen.contains declaration do
      seen := seen.insert declaration
      let visibleName := privateToUserName declaration
      if oldNamespace.isPrefixOf visibleName ||
          oldModules.any (fun m => env.getModuleIdxFor? declaration == some m) then
        throwError "Original Edition declaration used by {target}: {declaration}"
      reached := reached.insert visibleName
      let some info := env.find? declaration
        | throwError "Missing dependency of {target}: {declaration}"
      for dependency in info.getUsedConstantsAsSet do
        unless seen.contains dependency do pending := pending.push dependency
  for dependency in required do
    unless reached.contains dependency do
      throwError "Expected {target} to use {dependency}"

set_option maxHeartbeats 6000000 in
run_cmd do
  let env ← getEnv
  let originalModule := `P.Arithmetic.B.BinaryEliminationAndFiniteIntersections
  let baseModule := `P.Arithmetic.P.PolynomialValueSetsOnIntegerLattice
  let teachingModule := `Notes.BinaryCurveElimination.Proof
  let some originalIndex := env.getModuleIdx? originalModule
    | throwError "Missing actual Edition comparison module {originalModule}"
  let some baseIndex := env.getModuleIdx? baseModule
    | throwError "Missing the Edition base type module {baseModule}"
  let some teachingIndex := env.getModuleIdx? teachingModule
    | throwError "Missing independent teaching module {teachingModule}"
  let stages : List (Name × Name × List Name) := [
    (``exists_bezout_constant_polynomial, ``existsCoefficientBezout,
      [`BinaryCurveElimination.clearBezoutCoefficients,
        ``IsLocalization.integerNormalization_spec,
        ``Polynomial.IsPrimitive.irreducible_iff_irreducible_map_fraction_map,
        ``Polynomial.IsPrimitive.dvd_iff_fraction_map_dvd_fraction_map]),
    (``exists_bezout_first_variable, ``existsFirstAxisBezout,
      [``existsCoefficientBezout, ``Polynomial.Bivariate.equivMvPolynomial]),
    (``exists_bezout_second_variable, ``existsSecondAxisBezout,
      [``existsFirstAxisBezout, ``MvPolynomial.renameEquiv]),
    (``dvd_of_common_parametrization, ``dividesOfCommonParametrization,
      [``existsFirstAxisBezout, ``existsSecondAxisBezout,
        `BinaryCurveElimination.evaluateBezoutAtCommonZero, ``Polynomial.comp_eq_zero_iff]),
    (``finite_common_integer_zeros, ``finiteCommonIntegerZeros,
      [``existsFirstAxisBezout, ``existsSecondAxisBezout,
        `BinaryCurveElimination.evaluateBezoutAtCommonZero, ``Polynomial.finite_setOfPred_isRoot])]
  let standard : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  for (old, teaching, required) in stages do
    unless env.getModuleIdxFor? old == some originalIndex &&
        env.getModuleIdxFor? teaching == some teachingIndex do
      throwError "Wrong declaration origin: {old}, {teaching}"
    for name in [old, teaching] do
      unless (← getConstInfo name).isTheorem do
        throwError "Expected a theorem: {name}"
      let used ← collectAxioms name
      let unexpected := used.filter fun axiomName => !(standard.contains axiomName)
      unless unexpected.isEmpty do
        throwError "Unexpected axioms in {name}: {unexpected}"
    audit teaching required [originalIndex, baseIndex]
  logInfo "Checked five complete theorem types, native declaration origins, ordinary axioms and proof dependencies"

end BinaryCurveElimination.Check
