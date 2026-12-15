import P.AdditionalResults.C.CentralizerOfNonScalar2x2Matrix
import Centralizer
import Lean

open MatrixCentralizerTeaching

universe u

set_option smartUnfolding false in
example : (type_of% @eqScalarAddMultipleOfCommute.{u}) =
    (type_of% @Matrix.eq_add_smul_of_commute_not_scalar.{u}) := rfl

open Lean in
run_cmd do
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  for decl in [``eqScalarAddMultipleOfCommute, ``Matrix.eq_add_smul_of_commute_not_scalar] do
    let axs ← collectAxioms decl
    unless axs.size == allowed.length && axs.all allowed.contains do
      throwError "Unexpected axioms in {decl}: {axs}"
    logInfo m!"Checked {decl}, axioms: {axs}"
  -- Audit the proof and its new private helper declarations.
  let env ← getEnv
  let some sourceIdx := env.getModuleIdx? `P.AdditionalResults.C.CentralizerOfNonScalar2x2Matrix
    | throwError "Edition source module not loaded"
  let some teachingIdx := env.getModuleIdx? `Centralizer
    | throwError "Teaching module not loaded"
  let mut pending := [``eqScalarAddMultipleOfCommute]
  let mut seen : NameSet := {}
  while let decl :: rest := pending do
    pending := rest
    unless seen.contains decl do
      seen := seen.insert decl
      let info ← getConstInfo decl
      if info.value? (allowOpaque := true) |>.isNone then
        throwError "Missing teaching proof value: {decl}"
      for dep in info.getUsedConstantsAsSet do
        if let some origin := env.getModuleIdxFor? dep then
          if origin == sourceIdx then
            throwError "Teaching declaration {decl} uses its Edition source: {dep}"
          if origin == teachingIdx then
            pending := dep :: pending
  let visibleNames := seen.foldl (fun s decl => s.insert (privateToUserName decl)) ({} : NameSet)
  for helper in [`MatrixCentralizerTeaching.commutationEntry, `MatrixCentralizerTeaching.scalarResidual,
      `MatrixCentralizerTeaching.spanFromUpperCorner, `MatrixCentralizerTeaching.spanFromDiagonal] do
    unless visibleNames.contains helper do
      throwError "Expected private helper was not audited: {helper}"
