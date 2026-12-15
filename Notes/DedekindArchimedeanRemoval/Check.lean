import P.Zeta.I.InverseGammaFactorProperties
import Notes.DedekindArchimedeanRemoval.Proof
import Lean

open Complex
open DedekindArchimedeanRemoval
open ZetaTheory.AuxiliaryInterpolation.DedekindZeroLocation

set_option smartUnfolding false in
example : @inverseArchimedeanFactor = @inverseGammaFactor := rfl
example : (type_of% @absoluteDiscriminantNonzero) = (type_of% @abs_discr_ne_zero) := rfl
example :
    (type_of% @inverseArchimedeanFactorEntire) = (type_of% @differentiable_inverseGammaFactor) := rfl
example : (type_of% @inverseArchimedeanFactorAtOrigin) = (type_of% @inverseGammaFactor_zero) := rfl
example : (type_of% @complexGammaFactorNonzero) = (type_of% @gammaC_ne_zero) := rfl
example : (type_of% @inverseArchimedeanFactorNonzero) = (type_of% @inverseGammaFactor_ne_zero) := rfl

namespace DedekindArchimedeanRemoval.Check

open Lean Elab Command

private def audit (target : Name) (required : List Name := []) : CommandElabM Unit := do
  let env ← getEnv
  let oldNamespace := `ZetaTheory.AuxiliaryInterpolation.DedekindZeroLocation
  let mut seen : NameSet := {}
  let mut reached : NameSet := {}
  let mut pending : Array Name := #[target]
  while !pending.isEmpty do
    let declaration := pending.back!
    pending := pending.pop
    unless seen.contains declaration do
      seen := seen.insert declaration
      let visibleName := privateToUserName declaration
      if oldNamespace.isPrefixOf visibleName then
        throwError "Original factor declaration used by {target}: {declaration}"
      reached := reached.insert visibleName
      if let some info := env.find? declaration then
        for input in info.getUsedConstantsAsSet do
          unless seen.contains input do
            pending := pending.push input
  for input in required do
    unless reached.contains input do
      throwError "Expected {target} to use {input}"
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let used ← collectAxioms target
  let unexpected := used.filter fun a => !(allowed.contains a)
  unless unexpected.isEmpty do
    throwError "Unexpected axioms in {target}: {unexpected}"
  logInfo m!"Checked {target}: axioms {used}"

set_option maxHeartbeats 6000000 in
run_cmd do
  audit ``inverseArchimedeanFactor
  audit ``absoluteDiscriminantNonzero
  audit ``inverseArchimedeanFactorEntire
    [``absoluteDiscriminantNonzero, ``differentiable_Gammaℝ_inv, ``differentiable_Gammaℂ_inv]
  audit ``inverseArchimedeanFactorAtOrigin
    [`DedekindArchimedeanRemoval.atLeastOneArchimedeanPlace]
  audit ``complexGammaFactorNonzero [``Gammaℝ_mul_Gammaℝ_add_one]
  audit ``inverseArchimedeanFactorNonzero
    [``absoluteDiscriminantNonzero, ``complexGammaFactorNonzero]

end DedekindArchimedeanRemoval.Check
