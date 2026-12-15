import P.AdditionalResults.P.PrimeDiagonalModularPolynomialCongruence
import Notes.CyclotomicIdealContraction.DiagonalCongruence
import Lean

open CyclotomicIdealContraction

set_option smartUnfolding false in
example : (type_of% @diagonalModularPolyReduction) =
    (type_of% @ModularInvariant.diagonalModularPoly_mod_prime) := rfl

private def diagonalCongruenceBinders : Lean.Expr → List Lean.BinderInfo
  | .forallE _ _ body mode => mode :: diagonalCongruenceBinders body
  | _ => []

open Lean in
set_option maxHeartbeats 32000000 in
run_cmd do
  let env ← getEnv
  let original := ``ModularInvariant.diagonalModularPoly_mod_prime
  let contractionSource := ``ModularInvariant.prime_dvd_of_mem_span_one_sub_zeta
  let proof := ``diagonalModularPolyReduction
  unless diagonalCongruenceBinders (← getConstInfo proof).type ==
      diagonalCongruenceBinders (← getConstInfo original).type do
    throwError "Binder modes differ from the original diagonal congruence"
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  for decl in [original, proof] do
    let extra := (← collectAxioms decl).filter fun name => !(allowed.contains name)
    unless extra.isEmpty do
      throwError "Unexpected axioms in {decl}: {extra}"
  let some originalModule := env.getModuleIdxFor? original
    | throwError "Cannot locate the original congruence module"
  let some originalContractionModule := env.getModuleIdxFor? contractionSource
    | throwError "Cannot locate the original contraction module"
  let mut seen : NameSet := {}
  let mut pending : Array Name := #[proof]
  while !pending.isEmpty do
    let name := pending.back!
    pending := pending.pop
    unless seen.contains name do
      seen := seen.insert name
      let origin := env.getModuleIdxFor? name
      if origin == some originalModule || origin == some originalContractionModule then
        throwError "Linked proof delegates to an original result: {name}"
      if let some info := env.find? name then
        for dependency in info.getUsedConstantsAsSet do
          unless seen.contains dependency do pending := pending.push dependency
  for need in [``ModularInvariant.exists_corrected_product_expansion,
      ``ModularForm.HasQExpansionWithPole.level_one_of_translation_invariant2,
      ``ModularForm.exists_polynomial_in_j_of_invariant, ``ModularInvariant.eq_of_eval_j_eq,
      ``Polynomial.map_injective, ``primeDvdOfMemSpanOneSubZeta,
      ``Ideal.exists_ideal_over_prime_of_isIntegral_of_isDomain] do
    unless seen.contains need do
      throwError "Missing mathematical step: {need}"
  logInfo "Exact original diagonal congruence, usual axioms, and both descents checked."
