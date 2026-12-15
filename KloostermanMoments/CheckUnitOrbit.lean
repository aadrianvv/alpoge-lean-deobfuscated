module

import all UnitOrbit
import all FourthMoment
import all ReciprocalSumQuadruples
import all P.AdditionalResults.P.PrimeKloostermanThreeQuarterBound
meta import Lean

/-!
Compare the exact private left-nonzero bound and public symmetric bound
from P.M88689:11–65, as well as both P.M18736 reindexing identities.
Also verify that the bound really consumes the readable orbit and moment
proofs, not the original Edition arguments.
-/

open KloostermanMomentTeaching

set_option smartUnfolding false in
example : @kloostermanValue = @ZMod.kloostermanSum := rfl

set_option smartUnfolding false in
example :
    (type_of% @primeKloostermanFourthPowerLe) =
      (type_of% @ZMod.kloosterman_norm_pow_four_le) := rfl

private def orbitBinderModes : Lean.Expr → List Lean.BinderInfo
  | .forallE _ _ body mode => mode :: orbitBinderModes body
  | _ => []

open Lean Elab Command in
set_option maxHeartbeats 24000000 in
run_cmd do
  let env ← getEnv
  let privateNames := env.constants.fold (init := ({} : NameMap Name)) fun names decl _ =>
    match privateToUserName? decl with
    | some visible => names.insert visible decl
    | none => names
  let requiredPrivate := fun visible =>
    match privateNames.find? visible with
    | some name => pure name
    | none => throwError "Cannot find private declaration {visible}"
  let editionLeft ← requiredPrivate `ZMod.kloosterman_pow_four_le_of_left_ne
  let teachingLeft ← requiredPrivate `KloostermanMomentTeaching.primeFourthPowerLeOfLeftNe
  let teachingScale ← requiredPrivate `KloostermanMomentTeaching.rescaleCoefficients
  let teachingSwap ← requiredPrivate `KloostermanMomentTeaching.swapCoefficients
  let finalBound := ``primeKloostermanFourthPowerLe
  let orbit := ``unitOrbitFourthPowerLeMoment
  let total := ``primeFourthMomentBound
  let identity := ``kloostermanFourthMoment
  let count := ``ReciprocalSumTeaching.cardEqualSumReciprocalSumLe
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  for (newDecl, oldDecl) in [
      (teachingScale, ``ZMod.kloostermanSum_mul_unit),
      (teachingSwap, ``ZMod.kloostermanSum_comm),
      (teachingLeft, editionLeft),
      (finalBound, ``ZMod.kloosterman_norm_pow_four_le)] do
    let sameType ← liftTermElabM <| Meta.isDefEq
      (← getConstInfo newDecl).type (← getConstInfo oldDecl).type
    unless sameType &&
        orbitBinderModes (← getConstInfo newDecl).type ==
          orbitBinderModes (← getConstInfo oldDecl).type do
      throwError "Statement or binder mismatch: {newDecl} and {oldDecl}"
    for decl in [newDecl, oldDecl] do
      let extra := (← collectAxioms decl).filter (fun axiomName => !(allowed.contains axiomName))
      unless extra.isEmpty do
        throwError "Unexpected axioms in {decl}: {extra}"
  let orbitExtra := (← collectAxioms orbit).filter (fun axiomName => !(allowed.contains axiomName))
  unless orbitExtra.isEmpty do
    throwError "Unexpected orbit axioms: {orbitExtra}"
  let archiveModules : List Name := [
    `P.AdditionalResults.P.PrimeKloostermanThreeQuarterBound,
    `P.AdditionalResults.P.PrimeKloostermanZeroCoefficient,
    `P.AdditionalResults.K.KloostermanFourthMomentIdentity,
    `P.AdditionalResults.K.KloostermanSumSymmetries,
    `P.AdditionalResults.F.FiniteFieldReciprocalSumQuadruples]
  let archiveIndices ← archiveModules.mapM fun sourceModule => do
    let some index := env.getModuleIdx? sourceModule
      | throwError "Cannot find imported Edition module {sourceModule}"
    pure index
  let mut seen : NameSet := {}
  let mut pending : Array Name := #[finalBound]
  while !pending.isEmpty do
    let name := pending.back!
    pending := pending.pop
    unless seen.contains name do
      seen := seen.insert name
      if (env.getModuleIdxFor? name).any archiveIndices.contains then
        throwError "Teaching proof depends on an Edition declaration: {name}"
      if let some info := env.find? name then
        for dependency in info.getUsedConstantsAsSet do
          unless seen.contains dependency do pending := pending.push dependency
  for need in [teachingScale, teachingSwap, teachingLeft, orbit, total, identity, count] do
    unless seen.contains need do
      throwError "Missing teaching dependency: {need}"
  logInfo "Exact original statements and binders, usual axioms, and the independent orbit/moment route checked."
