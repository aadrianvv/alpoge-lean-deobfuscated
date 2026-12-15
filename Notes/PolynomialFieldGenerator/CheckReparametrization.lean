import P.Arithmetic.P.PolynomialGeneratorAndReparametrization
import Notes.PolynomialFieldGenerator.Reparametrize
import Lean

open ArithmeticCore.Deduction2.BinaryValues2.RationalCurveParam.PolynomialParametrization2

universe u

set_option smartUnfolding false in
example :
    (type_of% @PolynomialFieldGenerator.existsCommonRightFactorWithInverse.{u}) =
      (type_of% @exists_common_right_factor_with_inverse.{u}) := rfl

open Lean in
set_option maxHeartbeats 6000000 in
run_cmd do
  let env ← getEnv
  let originalAnchors := [``exists_common_right_factor_with_inverse, ``aeval_comp_pair_eq_comp_aeval,
    ``coeff_degree_le_of_dvd_difference, ``ArithmeticCore.Deduction2.BinaryValues2.val]
  let originalModules ← originalAnchors.mapM fun anchor =>
    match env.getModuleIdxFor? anchor with
    | some index => pure index
    | none => throwError "Could not locate imported source module for {anchor}"
  let theoremName := ``PolynomialFieldGenerator.existsCommonRightFactorWithInverse
  unless (← getConstInfo theoremName).isTheorem do
    throwError "{theoremName} is not a theorem"
  let mut seen : NameSet := {}
  let mut phases : NameSet := {}
  let mut pending : Array Name := #[theoremName]
  while !pending.isEmpty do
    let name := pending.back!
    pending := pending.pop
    unless seen.contains name do
      seen := seen.insert name
      let thisPhase := privateToUserName name
      if originalModules.any (fun index => env.getModuleIdxFor? name == some index) ||
          (`RatFunc.Luroth).isPrefixOf thisPhase then
        throwError "Teaching proof delegates to an original proof or Lüroth's theorem: {name}"
      phases := phases.insert thisPhase
      if let some info := env.find? name then
        for dependency in info.getUsedConstantsAsSet do
          unless seen.contains dependency do
            pending := pending.push dependency
  for phase in [``PolynomialFieldGenerator.existsPolynomialGenerator,
      ``PolynomialQuotientDescent.existsPolynomialComposition,
      `PolynomialFieldGenerator.polynomialMemberFactors,
      `PolynomialFieldGenerator.rationalWitnessForGenerator,
      `PolynomialFieldGenerator.evaluatePairAfterComposition,
      `PolynomialFieldGenerator.compositionByNonconstantInjective,
      ``IntermediateField.mem_adjoin_simple_iff, ``IntermediateField.mem_adjoin_range_iff,
      ``MvPolynomial.comp_aeval_apply] do
    unless phases.contains phase do
      throwError "Missing the factor, rational witness or substitution step {phase}"
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let axioms ← collectAxioms theoremName
  let extra := axioms.filter fun axiomName => !(allowed.contains axiomName)
  unless extra.isEmpty do
    throwError "Unexpected axioms in {theoremName}: {extra}"
  logInfo m!"Checked {theoremName}: exact type, isolated proof, axioms {axioms}"
