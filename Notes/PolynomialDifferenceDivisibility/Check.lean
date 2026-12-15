import P.Arithmetic.C.CoefficientDegreeFromDifferenceDivisibility
import Notes.PolynomialDifferenceDivisibility.Degree
import Lean

open ArithmeticCore.Deduction2.BinaryValues2.RationalCurveParam.PolynomialParametrization2
open Polynomial
open scoped Polynomial

universe u

set_option smartUnfolding false in
example :
    (type_of% @PolynomialDifferenceDivisibility.coefficientSwap.{u}) =
      (type_of% @coeff_coeff_swap2.{u}) := rfl

set_option smartUnfolding false in
example :
    (type_of% @PolynomialDifferenceDivisibility.degreeOfDifference.{u}) =
      (type_of% @nat_degree_map_sub_constant.{u}) := rfl

set_option smartUnfolding false in
example :
    (type_of% @PolynomialDifferenceDivisibility.coefficientDegreeLe.{u}) =
      (type_of% @coeff_degree_le_of_dvd_difference.{u}) := rfl

open Lean in
set_option maxHeartbeats 6000000 in
run_cmd do
  let env ← getEnv
  let some oldModule := env.getModuleIdxFor? ``coeff_degree_le_of_dvd_difference
    | throwError "Could not locate the original degree comparison"
  let some oldPrerequisite := env.getModuleIdxFor? ``ArithmeticCore.Deduction2.BinaryValues2.val
    | throwError "Could not locate the original Mathlib-only prerequisite"
  for (decl, phases) in
      [(``PolynomialDifferenceDivisibility.coefficientSwap,
          [``Polynomial.Bivariate.swap_monomial_monomial]),
       (``PolynomialDifferenceDivisibility.degreeOfDifference,
          [``Polynomial.natDegree_map_eq_of_injective]),
       (``PolynomialDifferenceDivisibility.coefficientDegreeLe,
          [`PolynomialDifferenceDivisibility.coefficientDegreeSeenAfterSwap,
           `PolynomialDifferenceDivisibility.rightFactorIsScalar,
           ``PolynomialDifferenceDivisibility.coefficientSwap,
           ``PolynomialDifferenceDivisibility.degreeOfDifference,
           ``Polynomial.natDegree_mul, ``Polynomial.leadingCoeff_mul])] do
    unless (← getConstInfo decl).isTheorem do
      throwError "{decl} is not a theorem"
    let mut seen : NameSet := {}
    let mut phaseNames : NameSet := {}
    let mut pending : Array Name := #[decl]
    while !pending.isEmpty do
      let name := pending.back!
      pending := pending.pop
      unless seen.contains name do
        seen := seen.insert name
        if env.getModuleIdxFor? name == some oldModule ||
            env.getModuleIdxFor? name == some oldPrerequisite then
          throwError "Teaching proof delegates to an original Edition module: {name}"
        phaseNames := phaseNames.insert (privateToUserName name)
        if let some info := env.find? name then
          for dependency in info.getUsedConstantsAsSet do
            unless seen.contains dependency do
              pending := pending.push dependency
    for phase in phases do
      unless phaseNames.contains phase do
        throwError "Missing the variable-swap or two-degree step {phase}"
    let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
    let axioms ← collectAxioms decl
    let extra := axioms.filter fun axiomName => !(allowed.contains axiomName)
    unless extra.isEmpty do
      throwError "Unexpected axioms in {decl}: {extra}"
    logInfo m!"Checked {decl}: exact type, isolated proof, axioms {axioms}"

-- Y − X² has the coefficient c(X) = −X². It cannot divide c(Y) − c(X).
example :
    ¬ (X - C ((X : ℚ[X]) ^ 2) : ℚ[X][X]) ∣
      (-((X : ℚ[X]) ^ 2)).map C - C (-((X : ℚ[X]) ^ 2)) := by
  intro divides
  have selected : (X - C ((X : ℚ[X]) ^ 2) : ℚ[X][X]).coeff 0 = -((X : ℚ[X]) ^ 2) := by
    rw [coeff_sub, coeff_X_zero, coeff_C_zero, zero_sub]
  have innerDegree : (-((X : ℚ[X]) ^ 2)).natDegree = 2 := by
    rw [natDegree_neg, natDegree_X_pow]
  have outerDegree : (X - C ((X : ℚ[X]) ^ 2) : ℚ[X][X]).natDegree = 1 := by
    rw [natDegree_sub_C, natDegree_X]
  have positive : 0 < (-((X : ℚ[X]) ^ 2)).natDegree := by rw [innerDegree]; decide
  have impossible := PolynomialDifferenceDivisibility.coefficientDegreeLe selected positive divides
  rw [innerDegree, outerDegree] at impossible
  omega
