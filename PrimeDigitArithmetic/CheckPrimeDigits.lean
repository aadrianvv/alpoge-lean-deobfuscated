import P.PrimeCoordinates.P.PrimePowerBinomialReduction
import P.PrimeCoordinates.P.PrimePowerBinomialIdentities
import PrimeDigitArithmetic.PrimeDigits
import Lean

/-!
Direct type checks against the two unchanged Edition modules for the
byte-identical archive copies of P.M49038.
-/

set_option smartUnfolding false in
example :
    (type_of% @PrimeDigitTeaching.castIntChooseDropDigits) =
      (type_of% @AuxiliaryTheory.PrimeCoordinates.FiltrationSteps.cast_int_choose_prime_pow_mul) :=
  rfl

set_option smartUnfolding false in
example :
    (type_of% @PrimeDigitTeaching.castIntChooseDropDigits) =
      (type_of% @AuxiliaryTheory.PrimeCoordinates.BinomialFiltrationBounds.cast_int_choose_prime_pow_mul) :=
  rfl

open Lean in
run_cmd do
  let teaching := ``PrimeDigitTeaching.castIntChooseDropDigits
  let originals := [``AuxiliaryTheory.PrimeCoordinates.FiltrationSteps.cast_int_choose_prime_pow_mul,
    ``AuxiliaryTheory.PrimeCoordinates.BinomialFiltrationBounds.cast_int_choose_prime_pow_mul]
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  for declaration in teaching :: originals do
    let axioms ← collectAxioms declaration
    let extras := axioms.filter fun axiomName => !(allowed.contains axiomName)
    unless extras.isEmpty do
      throwError "Unexpected axioms in {declaration}: {extras}"
  let env ← getEnv
  let mut seen : NameSet := {}
  let mut pending : Array Name := #[teaching]
  while !pending.isEmpty do
    let name := pending.back!
    pending := pending.pop
    unless seen.contains name do
      seen := seen.insert name
      if originals.contains name then
        throwError "Teaching proof delegates to an original declaration: {name}"
      if let some info := env.find? name then
        for dependency in info.getUsedConstantsAsSet do
          unless seen.contains dependency do
            pending := pending.push dependency
  logInfo "Both exact types match; only standard axioms and no archived proof calls."
