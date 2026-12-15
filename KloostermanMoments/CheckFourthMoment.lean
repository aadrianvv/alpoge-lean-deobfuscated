import FourthMoment
import P.AdditionalResults.K.KloostermanFourthMomentIdentity
import Lean

/-!
Compare the exact Edition identity from P.M78138:42–54, plus the
value of the sum definition P.M18736:9–10. The count definition is
the existing checked P.M96949 teaching definition.
-/

set_option smartUnfolding false in
example :
    @KloostermanMomentTeaching.kloostermanValue = @ZMod.kloostermanSum := rfl

set_option smartUnfolding false in
example :
    (type_of% @KloostermanMomentTeaching.kloostermanFourthMoment) =
      (type_of% @ZMod.kloosterman_fourth_moment) := rfl

universe u

set_option smartUnfolding false in
example {R : Type u} [CommRing R] [Fintype R] [DecidableEq R] :
    @ReciprocalSumTeaching.equalSumReciprocalSumQuadruples R _ _ _ =
      @equalSumInvSumQuadruples R _ _ _ := rfl

private def binderModes : Lean.Expr → List Lean.BinderInfo
  | .forallE _ _ body mode => mode :: binderModes body
  | _ => []

open Lean in
set_option maxHeartbeats 24000000 in
run_cmd do
  let adapted := ``KloostermanMomentTeaching.kloostermanFourthMoment
  let archive := ``ZMod.kloosterman_fourth_moment
  let bound := ``KloostermanMomentTeaching.primeFourthMomentBound
  let counting := ``ReciprocalSumTeaching.cardEqualSumReciprocalSumLe
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  unless binderModes (← getConstInfo adapted).type == binderModes (← getConstInfo archive).type do
    throwError "Binder modes differ from the Edition statement"
  for declaration in [adapted, archive, bound] do
    let axioms ← collectAxioms declaration
    let extras := axioms.filter fun axiomName => !(allowed.contains axiomName)
    unless extras.isEmpty do
      throwError "Unexpected axioms in {declaration}: {extras}"
  let env ← getEnv
  let mut seen : NameSet := {}
  let mut pending : Array Name := #[bound]
  while !pending.isEmpty do
    let name := pending.back!
    pending := pending.pop
    unless seen.contains name do
      seen := seen.insert name
      if name == archive || name == ``card_equal_sum_inv_sum_le then
        throwError "Proof delegates to an original result: {name}"
      if let some info := env.find? name then
        for dependency in info.getUsedConstantsAsSet do
          unless seen.contains dependency do pending := pending.push dependency
  for need in [adapted, counting] do
    unless seen.contains need do
      throwError "Missing teaching dependency: {need}"
  logInfo "Exact moment type and binders, usual axioms, and both moment/count dependencies checked."
