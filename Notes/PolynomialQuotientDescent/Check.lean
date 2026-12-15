import P.Arithmetic.P.PolynomialGeneratorAndReparametrization
import Notes.PolynomialQuotientDescent.Descend
import Lean

open ArithmeticCore.Deduction2.BinaryValues2.RationalCurveParam.PolynomialParametrization2
open Polynomial
open scoped Polynomial

universe u

set_option smartUnfolding false in
example :
    (type_of% @PolynomialQuotientDescent.existsPolynomialComposition.{u}) =
      (type_of% @exists_comp_of_quotient_comp.{u}) := rfl

open Lean in
set_option maxHeartbeats 6000000 in
run_cmd do
  let env ← getEnv
  let originalAnchors := [``exists_comp_of_quotient_comp, ``eq_zero_of_comp_eq_zero,
    ``coeff_degree_le_of_dvd_difference, ``ArithmeticCore.Deduction2.BinaryValues2.val]
  let originalModules ← originalAnchors.mapM fun anchor =>
    match env.getModuleIdxFor? anchor with
    | some index => pure index
    | none => throwError "Could not locate imported source module for {anchor}"
  let theoremName := ``PolynomialQuotientDescent.existsPolynomialComposition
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
      if originalModules.any (fun index => env.getModuleIdxFor? name == some index) then
        throwError "Teaching proof delegates to an original Edition module: {name}"
      phases := phases.insert (privateToUserName name)
      if let some info := env.find? name then
        for dependency in info.getUsedConstantsAsSet do
          unless seen.contains dependency do
            pending := pending.push dependency
  for phase in [`PolynomialQuotientDescent.nonzeroAfterComposition,
      `PolynomialQuotientDescent.denominatorUnitAfterComposition,
      ``EuclideanDomain.mul_div_cancel', ``isCoprime_div_gcd_div_gcd, ``isUnit_iff_exists_inv',
      ``Polynomial.natDegree_comp, ``Polynomial.natDegree_eq_zero_of_isUnit] do
    unless phases.contains phase do
      throwError "Missing the gcd, Bézout inverse or degree step {phase}"
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let axioms ← collectAxioms theoremName
  let extra := axioms.filter fun axiomName => !(allowed.contains axiomName)
  unless extra.isEmpty do
    throwError "Unexpected axioms in {theoremName}: {extra}"
  logInfo m!"Checked {theoremName}: exact type, isolated proof, axioms {axioms}"

-- X is not a rational expression in X² with nonzero denominator.
example {r s : ℚ[X]} (nonzero : s.comp ((X : ℚ[X]) ^ 2) ≠ 0) :
    ¬ (X : ℚ[X]) * s.comp (X ^ 2) = r.comp (X ^ 2) := by
  intro crossEquation
  have positive : 0 < ((X : ℚ[X]) ^ 2).natDegree := by rw [natDegree_X_pow]; decide
  obtain ⟨q, composition⟩ :=
    PolynomialQuotientDescent.existsPolynomialComposition positive crossEquation nonzero
  have degree := congrArg natDegree composition
  rw [natDegree_X, natDegree_comp, natDegree_X_pow] at degree
  omega
