import P.Arithmetic.P.PolynomialGeneratorAndReparametrization
import Notes.PolynomialFieldGenerator.Generator
import Lean

open ArithmeticCore.Deduction2.BinaryValues2.RationalCurveParam.PolynomialParametrization2

universe u

set_option smartUnfolding false in
example :
    @PolynomialFieldGenerator.polynomialPairField.{u} = @polynomialPairField.{u} := rfl

set_option smartUnfolding false in
example :
    (type_of% @PolynomialFieldGenerator.liftMinimalPolynomial.{u}) =
      (type_of% @exists_polynomial_lift_minpoly.{u}) := rfl

set_option smartUnfolding false in
example :
    (type_of% @PolynomialFieldGenerator.existsPolynomialGenerator.{u}) =
      (type_of% @exists_polynomial_field_generator.{u}) := rfl

open Lean in
set_option maxHeartbeats 6000000 in
run_cmd do
  let env ← getEnv
  let originalAnchors := [``exists_polynomial_field_generator, ``coeff_degree_le_of_dvd_difference,
    ``exists_denominator_for_integral_values, ``ArithmeticCore.Deduction2.BinaryValues2.val]
  let originalModules ← originalAnchors.mapM fun anchor =>
    match env.getModuleIdxFor? anchor with
    | some index => pure index
    | none => throwError "Could not locate imported source module for {anchor}"
  for (decl, phases) in
      [(``PolynomialFieldGenerator.liftMinimalPolynomial,
          [`PolynomialFieldGenerator.parameterIntegral,
           `PolynomialFieldGenerator.differenceVanishesAtParameter,
           `PolynomialFieldGenerator.differenceMapsAgree,
           ``PolynomialDifferenceDivisibility.degreeOfDifference, ``minpoly.dvd,
           ``IsIntegrallyClosed.eq_map_mul_C_of_dvd]),
       (``PolynomialFieldGenerator.existsPolynomialGenerator,
          [``PolynomialFieldGenerator.liftMinimalPolynomial,
           `PolynomialFieldGenerator.someLiftedCoefficientNonconstant,
           ``PolynomialDifferenceDivisibility.coefficientDegreeLe,
           ``RatFunc.finrank_eq_max_natDegree, ``IntermediateField.eq_of_le_of_finrank_le'])] do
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
        let thisPhase := privateToUserName name
        if originalModules.any (fun index => env.getModuleIdxFor? name == some index) ||
            (`RatFunc.Luroth).isPrefixOf thisPhase then
          throwError "Teaching proof delegates to an original proof or Lüroth's theorem: {name}"
        phaseNames := phaseNames.insert thisPhase
        if let some info := env.find? name then
          for dependency in info.getUsedConstantsAsSet do
            unless seen.contains dependency do
              pending := pending.push dependency
    for phase in phases do
      unless phaseNames.contains phase do
        throwError "Missing the monic lift, coefficient descent or rank step {phase}"
    let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
    let axioms ← collectAxioms decl
    let extra := axioms.filter fun axiomName => !(allowed.contains axiomName)
    unless extra.isEmpty do
      throwError "Unexpected axioms in {decl}: {extra}"
    logInfo m!"Checked {decl}: exact type, isolated proof, axioms {axioms}"
