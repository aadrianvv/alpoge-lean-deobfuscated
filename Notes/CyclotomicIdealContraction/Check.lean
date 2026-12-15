import P.AdditionalResults.I.IntegerDivisibilityFromCyclotomicIdeal
import Notes.CyclotomicIdealContraction.Contraction
import Lean

open CyclotomicIdealContraction

set_option smartUnfolding false in
example : (type_of% @primeDvdOfMemSpanOneSubZeta) =
    (type_of% @ModularInvariant.prime_dvd_of_mem_span_one_sub_zeta) := rfl

private def contractionBinderModes : Lean.Expr → List Lean.BinderInfo
  | .forallE _ _ body mode => mode :: contractionBinderModes body
  | _ => []

open Lean in
set_option maxHeartbeats 16000000 in
run_cmd do
  let env ← getEnv
  let source := ``ModularInvariant.prime_dvd_of_mem_span_one_sub_zeta
  let rationalHelper := ``ModularInvariant.exists_int_of_integral_rational
  let target := ``primeDvdOfMemSpanOneSubZeta
  unless contractionBinderModes (← getConstInfo target).type ==
      contractionBinderModes (← getConstInfo source).type do
    throwError "Binder modes differ from the original statement"
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  for decl in [source, target] do
    let extra := (← collectAxioms decl).filter fun name => !(allowed.contains name)
    unless extra.isEmpty do
      throwError "Unexpected axioms in {decl}: {extra}"
  let some sourceModule := env.getModuleIdxFor? source
    | throwError "Cannot locate the Edition theorem's module"
  let some helperModule := env.getModuleIdxFor? rationalHelper
    | throwError "Cannot locate the Edition helper's module"
  let mut seen : NameSet := {}
  let mut pending : Array Name := #[target]
  while !pending.isEmpty do
    let name := pending.back!
    pending := pending.pop
    unless seen.contains name do
      seen := seen.insert name
      let origin := env.getModuleIdxFor? name
      if origin == some sourceModule || origin == some helperModule then
        throwError "Teaching proof delegates to an original result: {name}"
      if let some info := env.find? name then
        for dependency in info.getUsedConstantsAsSet do
          unless seen.contains dependency do pending := pending.push dependency
  for need in [``Ideal.exists_ideal_over_prime_of_isIntegral_of_isDomain,
      ``CharP.charP_iff_prime_eq_zero, ``sub_pow_char, ``Ideal.mem_span_singleton] do
    unless seen.contains need do
      throwError "Missing teaching dependency: {need}"
  logInfo "Exact original type and binders, usual axioms, and the independent lying-over/Frobenius route checked."
