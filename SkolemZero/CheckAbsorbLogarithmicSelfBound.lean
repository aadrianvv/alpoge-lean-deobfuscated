import P.Roth.L.LogarithmicSelfBoundInversion
import SkolemZero.AbsorbLogarithmicSelfBound
import Lean

open ArithmeticCore.Roth2.Subspace2
open SkolemZeroTeaching

set_option smartUnfolding false in
example :
    (type_of% @absorbLogarithmicSelfBound) =
      (type_of% @le_of_le_add_mul_log) := rfl

open Lean in
run_cmd do
  let readable := ``absorbLogarithmicSelfBound
  let archived := ``le_of_le_add_mul_log
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let originalAxioms ← collectAxioms archived
  let readableAxioms ← collectAxioms readable
  unless (originalAxioms.all fun n => allowed.contains n) &&
      (readableAxioms.all fun n => originalAxioms.contains n) &&
      (originalAxioms.all fun n => readableAxioms.contains n) do
    throwError "Axiom mismatch: {originalAxioms}, {readableAxioms}"
  let env ← getEnv
  let some originalModule := env.getModuleIdx? `P.Roth.L.LogarithmicSelfBoundInversion
    | throwError "Missing the original P.M31919 Edition module"
  let teachingModule := env.getModuleIdx? `SkolemZero.AbsorbLogarithmicSelfBound
  let mut seen : NameSet := {}
  let mut pending : Array Name := #[readable]
  while !pending.isEmpty do
    let name := pending.back!
    pending := pending.pop
    unless seen.contains name do
      seen := seen.insert name
      let owner := env.getModuleIdxFor? name
      if owner == some originalModule then
        throwError "The teaching proof delegates to an original declaration: {name}"
      if owner == teachingModule then
        if let some info := env.find? name then
          for dep in info.getUsedConstantsAsSet do
            unless seen.contains dep do pending := pending.push dep
  unless seen.contains ``monotone_of_deriv_nonneg do
    throwError "Missing the monotonicity proof from the derivative"
  logInfo "Exact original type and standard axiom set match; the new proof uses derivative monotonicity."
