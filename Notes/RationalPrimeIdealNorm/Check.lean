module

import Mathlib.Algebra.CharZero.Infinite
import Mathlib.NumberTheory.Padics.HeightOneSpectrum
import Mathlib.NumberTheory.NumberField.Discriminant.Defs
import Mathlib.RingTheory.DedekindDomain.Factorization
import Mathlib.RingTheory.Ideal.Norm.AbsNorm
import Mathlib.Data.ZMod.QuotientRing
import all P.Zeta.R.RationalPrimeNormsAndDiscriminantFiniteness
import all Notes.RationalPrimeIdealNorm.Proof
meta import Lean

namespace RationalPrimeIdealNormReplay

open Lean
open ZetaTheory.LocalFactors.CharacterMap
open RationalPrimeIdealNormTeaching

-- Kernel equality of all seven complete theorem types.
set_option smartUnfolding false in
example : (type_of% @RatPrimeNorms.abs_norm_eq_nat_generator2) =
    (type_of% @rationalPrimeNormEqualsGenerator) := rfl

set_option smartUnfolding false in
example : (type_of% @abs_norm_prime_rat) =
    (type_of% @rationalPrimeNormIsPrime) := rfl

set_option smartUnfolding false in
example : (type_of% @abs_norm_injective_rat) =
    (type_of% @rationalPrimeNormInjective) := rfl

set_option smartUnfolding false in
example : (type_of% @exists_rat_prime_absNorm_eq) =
    (type_of% @existsRationalPrimeOfNorm) := rfl

set_option smartUnfolding false in
example : (type_of% @two_le_place_absNorm) =
    (type_of% @placeNormAtLeastTwo) := rfl

set_option smartUnfolding false in
example : (type_of% @finite_rat_primes_dvd_discr) =
    (type_of% @finiteRationalPrimesDividingDiscriminant) := rfl

set_option smartUnfolding false in
example : (type_of% @finite_primes_above5) =
    (type_of% @finitePrimesAboveFiniteRationalSet) := rfl

meta section

private def binderModes : Expr → List BinderInfo
  | .forallE _ _ body mode => mode :: binderModes body
  | _ => []

/-- Collect checked proof inputs; no declaration may be owned by the original module. -/
private partial def proofInputs (env : Environment) (source : ModuleIdx)
    (pending : List (Name × List Name)) (seen : NameSet) : Except String NameSet := do
  match pending with
  | [] => return seen
  | (declaration, parents) :: rest =>
    let path := declaration :: parents
    let owner := env.getModuleIdxFor? declaration
    if owner.any (fun idx => idx.toNat == source.toNat) then
      throw s!"The teaching proof uses the original module: {path.reverse}"
    if seen.contains declaration then
      return ← proofInputs env source rest seen
    let visited := seen.insert declaration
    -- An earlier module cannot depend on the original.
    if owner.any (fun idx => decide (idx.toNat < source.toNat)) then
      return ← proofInputs env source rest visited
    let some info := env.checked.get.find? declaration
      | throw s!"Missing kernel declaration during proof audit: {declaration}"
    if let .axiomInfo _ := info then
      throw s!"Cannot inspect dependency at or after the original module: {declaration}"
    let next := info.getUsedConstantsAsSet.toArray.toList.map (fun dependency => (dependency, path))
    proofInputs env source (next ++ rest) visited

run_cmd do
  let env := (← getEnv).setExporting false
  let original := `P.Zeta.R.RationalPrimeNormsAndDiscriminantFiniteness
  let teaching := `Notes.RationalPrimeIdealNorm.Proof
  let some sourceIndex := env.getModuleIdx? original | throwError "Missing the original module"
  let some teachingIndex := env.getModuleIdx? teaching | throwError "Missing the teaching module"
  unless sourceIndex.toNat < teachingIndex.toNat do
    throwError "Import the original before the teaching module"
  let declarations := [(``RatPrimeNorms.abs_norm_eq_nat_generator2, ``rationalPrimeNormEqualsGenerator),
    (``abs_norm_prime_rat, ``rationalPrimeNormIsPrime),
    (``abs_norm_injective_rat, ``rationalPrimeNormInjective),
    (``exists_rat_prime_absNorm_eq, ``existsRationalPrimeOfNorm),
    (``two_le_place_absNorm, ``placeNormAtLeastTwo),
    (``finite_rat_primes_dvd_discr, ``finiteRationalPrimesDividingDiscriminant),
    (``finite_primes_above5, ``finitePrimesAboveFiniteRationalSet)]
  let allowedAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  for (old, readable) in declarations do
    unless (env.getModuleIdxFor? old).any (fun idx => idx.toNat == sourceIndex.toNat) do
      throwError "Wrong source module for {old}"
    unless (env.getModuleIdxFor? readable).any (fun idx => idx.toNat == teachingIndex.toNat) do
      throwError "Wrong teaching module for {readable}"
    let some (.thmInfo a) := env.checked.get.find? old
      | throwError "Missing original theorem: {old}"
    let some (.thmInfo b) := env.checked.get.find? readable
      | throwError "Missing teaching theorem: {readable}"
    unless a.levelParams == b.levelParams && binderModes a.type == binderModes b.type do
      throwError "The original and teaching universe parameters or binder modes differ for {readable}"
    unless a.type.eqv b.type do
      logInfo "Structural type shape differs for {readable}; the kernel equality proved above still holds."
    for declaration in [old, readable] do
      let extra := (← collectAxioms declaration).filter (fun n => !(allowedAxioms.contains n))
      unless extra.isEmpty do throwError "Unexpected axioms in {declaration}: {extra}"

  for (result, required) in
      [(``rationalPrimeNormIsPrime, `RationalPrimeIdealNormTeaching.rationalPrimeNormEquiv),
        (``rationalPrimeNormInjective, `RationalPrimeIdealNormTeaching.rationalPrimeNormEquiv),
        (``existsRationalPrimeOfNorm, `RationalPrimeIdealNormTeaching.rationalPrimeNormEquiv),
        (``finitePrimesAboveFiniteRationalSet, `RationalPrimeIdealNormTeaching.finiteFibreOverRationalPrime)] do
    let some (.thmInfo thm) := env.checked.get.find? result | throwError "Missing proof of {result}"
    unless thm.value.getUsedConstantsAsSet.toArray.any (fun n =>
        (privateToUserName? n).getD n == required) do
      throwError "The teaching proof {result} does not use {required}"
  let roots := declarations.map (fun (_, readable) => (readable, []))
  let inputs ← match proofInputs env sourceIndex roots {} with
    | .error msg => throwError "{msg}"
    | .ok inputs => pure inputs
  for step in [``Ideal.quotientEquiv, ``Int.quotientSpanNatEquivZMod, ``Rat.HeightOneSpectrum.primesEquiv,
      ``Set.Finite.preimage, ``Ideal.finite_factors] do
    unless inputs.contains step do throwError "The checked proofs do not use {step}"
  logInfo "Seven exact original types; actual quotient, equivalence and finite-fibre inputs; no old proof module."

end

end RationalPrimeIdealNormReplay
