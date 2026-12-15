import P.Arithmetic.I.IntegralParametrizationOutsideFiniteSet
import Notes.CofiniteIntegralParametrization.Parametrize
import Lean

open ArithmeticCore.Deduction2.BinaryValues2
open ArithmeticCore.Deduction2.BinaryValues2.RationalCurveParam.PolynomialParametrization2
open Polynomial
open scoped Polynomial

set_option smartUnfolding false in
example :
    (type_of% @IntegralValueDenominators.existsUniformDenominator) =
      (type_of% @exists_denominator_for_integral_values) := rfl

set_option smartUnfolding false in
example :
    (type_of% @CofiniteIntegralParametrization.cofiniteIntegralParametrization) =
      (type_of% @integral_parametrization_cofinite) := rfl

namespace CofiniteIntegralParametrization.Check

open Lean Elab Command

/-- Audit all proof dependencies, including private helpers and imported theorems. -/
private def audit (teaching : Name) (oldAnchors forbiddenNames required : List Name) :
    CommandElabM Unit := do
  let env ← getEnv
  let forbiddenModules ← oldAnchors.mapM fun anchor =>
    match env.getModuleIdxFor? anchor with
    | some index => pure index
    | none => throwError "Could not locate imported source module for {anchor}"
  unless (← getConstInfo teaching).isTheorem do
    throwError "{teaching} is not a theorem"
  let mut seen : NameSet := {}
  let mut phases : NameSet := {}
  let mut pending : Array Name := #[teaching]
  while !pending.isEmpty do
    let name := pending.back!
    pending := pending.pop
    unless seen.contains name do
      seen := seen.insert name
      let phase := privateToUserName name
      if forbiddenModules.any (fun index => env.getModuleIdxFor? name == some index) ||
          forbiddenNames.any (fun oldName => oldName.isPrefixOf phase) then
        throwError "Teaching proof delegates to an original proof being translated: {name}"
      phases := phases.insert phase
      if let some info := env.find? name then
        for dependency in info.getUsedConstantsAsSet do
          unless seen.contains dependency do
            pending := pending.push dependency
  for phase in required do
    unless phases.contains phase do
      throwError "Missing proof step {phase} in {teaching}"
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let axioms ← collectAxioms teaching
  let extra := axioms.filter fun axiomName => !(allowed.contains axiomName)
  unless extra.isEmpty do
    throwError "Unexpected axioms in {teaching}: {extra}"
  logInfo m!"Checked {teaching}: exact type, explicit prerequisites, axioms {axioms}"

set_option maxHeartbeats 6000000 in
run_cmd do
  audit ``IntegralValueDenominators.existsUniformDenominator
    [``exists_denominator_for_integral_values, ``ArithmeticCore.Deduction2.BinaryValues2.val] []
    [`IntegralValueDenominators.integerLevelGivesRoot,
      `IntegralValueDenominators.levelDoesNotChangeLeadingCoefficient,
      `IntegralValueDenominators.multiplyByDenominatorMultiple,
      ``IsLocalization.integerNormalization_spec, ``den_dvd_of_is_root,
      ``IsFractionRing.mk'_num_den']
  -- The curve proof may use the old elimination and homogenization lemmas, but not
  -- the old inverse, its degree proof, the old denominator theorem, or the old conclusion.
  audit ``CofiniteIntegralParametrization.cofiniteIntegralParametrization
    [``integral_parametrization_cofinite, ``exists_common_right_factor_with_inverse,
      ``coeff_degree_le_of_dvd_difference]
    [``exists_denominator_for_integral_values]
    [``PolynomialFieldGenerator.existsCommonRightFactorWithInverse,
      ``IntegralValueDenominators.existsUniformDenominator,
      `CofiniteIntegralParametrization.coordinateIdentityModuloCurve,
      `CofiniteIntegralParametrization.coordinateAtOpenPoint,
      ``dvd_of_common_parametrization, ``finite_common_integer_zeros,
      ``map_homogenize_at_of_eq_mul]

end CofiniteIntegralParametrization.Check

-- For a constant zero polynomial every rational input has integer value.
example :
    ¬ (∃ a : ℚ, a ≠ 0 ∧ ∀ (τ : ℚ) (m : ℤ),
      (0 : ℚ[X]).eval τ = m → ∃ t : ℤ, (t : ℚ) = a * τ) := by
  rintro ⟨a, aNonzero, grid⟩
  obtain ⟨t, h⟩ := grid (a⁻¹ * (1 / 2)) 0 (by simp)
  have half : (t : ℚ) = 1 / 2 := by
    rwa [← mul_assoc, mul_inv_cancel₀ aNonzero, one_mul] at h
  have twoTimes : (2 : ℚ) * (t : ℚ) = 1 := by rw [half]; norm_num
  have intImpossible : (2 : ℤ) * t = 1 := by exact_mod_cast twoTimes
  omega
