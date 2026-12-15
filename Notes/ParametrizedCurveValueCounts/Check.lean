import Notes.ParametrizedCurveValueCounts.Count
import Notes.CofiniteIntegralParametrization.Parametrize
import Lean

open ArithmeticCore.Deduction2.BinaryValues2
open ArithmeticCore.Deduction2.BinaryValues2.CurveValueCount
open scoped Polynomial

set_option smartUnfolding false in
example :
    (type_of% @ParametrizedCurveValueCounts.sqrtCountParamCurve) =
      (type_of% @sqrt_count_param_curve) := rfl

namespace ParametrizedCurveValueCounts.Check

/-- The actual call in the parametrized branch, with the two readable proofs. -/
private theorem countViaCofinite (derivativeCount : PolyDerivLowerCount) (f G : BinaryPolynomial2)
    (p q : ℚ[X]) (curveIrreducible : Irreducible G)
    (nonconstant : 0 < p.natDegree ∨ 0 < q.natDegree)
    (curveIdentity : MvPolynomial.aeval ![p, q] G = 0) :
    ∃ L : Finset (ℚ[X] × ℚ[X]), (∀ ℓ ∈ L, MvPolynomial.aeval ![ℓ.1, ℓ.2] f = Polynomial.X) ∧
      ∃ C : ℝ, CurveValueCountBound f G L C := by
  obtain ⟨p₀, q₀, E, pointParameter⟩ :=
    CofiniteIntegralParametrization.cofiniteIntegralParametrization G p q
      curveIrreducible nonconstant curveIdentity
  exact ParametrizedCurveValueCounts.sqrtCountParamCurve derivativeCount f G p₀ q₀ E pointParameter

open Lean in
set_option maxHeartbeats 6000000 in
run_cmd do
  let env ← getEnv
  let theoremName := ``countViaCofinite
  unless (← getConstInfo theoremName).isTheorem do
    throwError "{theoremName} is not a theorem"
  let forbidden : List Name := [
    ``sqrt_count_param_curve,
    `ArithmeticCore.Deduction2.BinaryValues2.CurveValueCount.exists_curve_value_count_bound,
    `ArithmeticCore.Deduction2.BinaryValues2.curve_value_sqrt_count,
    `ArithmeticCore.Deduction2.BinaryValues2.integral_parametrization_cofinite,
    `ArithmeticCore.Deduction2.BinaryValues2.RationalCurveParam.PolynomialParametrization2.exists_common_right_factor_with_inverse,
    `ArithmeticCore.Deduction2.BinaryValues2.RationalCurveParam.PolynomialParametrization2.exists_denominator_for_integral_values]
  let mut seen : NameSet := {}
  let mut phases : NameSet := {}
  let mut pending : Array Name := #[theoremName]
  while !pending.isEmpty do
    let name := pending.back!
    pending := pending.pop
    unless seen.contains name do
      seen := seen.insert name
      let phase := privateToUserName name
      if forbidden.any (fun oldName => oldName.isPrefixOf phase) then
        throwError "Readable counting route delegates to an original proof being translated: {name}"
      phases := phases.insert phase
      if let some info := env.find? name then
        for dependency in info.getUsedConstantsAsSet do
          unless seen.contains dependency do
            pending := pending.push dependency
  for phase in [``ParametrizedCurveValueCounts.sqrtCountParamCurve,
      `ParametrizedCurveValueCounts.sectionOfDegreeOne,
      `ParametrizedCurveValueCounts.finiteBoundScales,
      ``CofiniteIntegralParametrization.cofiniteIntegralParametrization,
      ``PolynomialFieldGenerator.existsCommonRightFactorWithInverse,
      ``IntegralValueDenominators.existsUniformDenominator,
      ``eval_aeval_param, ``aeval_comp_param, ``card_le_with_exceptions,
      ``poly_values_sqrt_count] do
    unless phases.contains phase do
      throwError "Missing the parameter handoff, degree split or counting prerequisite {phase}"
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let axioms ← collectAxioms theoremName
  let extra := axioms.filter fun axiomName => !(allowed.contains axiomName)
  unless extra.isEmpty do
    throwError "Unexpected axioms in {theoremName}: {extra}"
  logInfo m!"Checked the parametrized-curve branch: exact type, cofinite handoff, axioms {axioms}"

end ParametrizedCurveValueCounts.Check
