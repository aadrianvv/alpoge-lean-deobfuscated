import Lean
import Notes.FiniteIntegralFibres.Proof
import P.Hyperbolicity.F.FiniteFibresOfIntegralAlgebras

/-! Compare the three exact source types via the reversible Edition. -/

namespace FiniteIntegralFibresReplay
open Lean Elab Command

private def binderModes : Expr → List BinderInfo
  | .forallE _ _ body mode => mode :: binderModes body
  | _ => []

/-- The teaching file may use Mathlib but not any part of the reading edition. -/
private def checkImports (env : Environment) (teaching : Name) : CommandElabM Unit := do
  let libraryRoots : List Name := [`Init, `Lean, `Std, `Mathlib, `Batteries, `Aesop, `Qq]
  let mut seen : NameSet := {}
  let mut pending : Array Name := #[teaching]
  while !pending.isEmpty do
    let current := pending.back!
    pending := pending.pop
    unless seen.contains current do
      seen := seen.insert current
      if ([`P, `Q, `R, `Statements] : List Name).contains current.getRoot then
        throwError "The teaching imports reach the reading edition: {current}"
      unless libraryRoots.any (fun n => n.isPrefixOf current) do
        let some idx := env.getModuleIdx? current
          | throwError "Missing teaching import module {current}"
        let some header := env.header.moduleData[idx.toNat]?
          | throwError "Cannot inspect teaching import module {current}"
        for dependency in header.imports do
          unless seen.contains dependency.module do
            pending := pending.push dependency.module

set_option maxHeartbeats 16000000 in
set_option smartUnfolding false in
run_cmd do
  let env ← getEnv
  let originalModule := `P.Hyperbolicity.F.FiniteFibresOfIntegralAlgebras
  let teachingModule := `Notes.FiniteIntegralFibres.Proof
  let some originalIndex := env.getModuleIdx? originalModule
    | throwError "Missing the P.M40572 reading module"
  let some teachingIndex := env.getModuleIdx? teachingModule
    | throwError "Missing the teaching module"
  checkImports env teachingModule
  let pairs := [
    (``ArithmeticCore.Hyperbolic2.ComplexPointApproximation.finite_algHom_fibre_of_integral,
      ``FiniteIntegralFibresTeaching.finiteFibreByGeneratorRoots),
    (``ArithmeticCore.Hyperbolic2.ComplexPointApproximation.exists_separating_element_of_finite,
      ``FiniteIntegralFibresTeaching.separatingElementByAffineLine),
    (``ArithmeticCore.Hyperbolic2.ComplexPointApproximation.exists_base_multiple_of_integral,
      ``FiniteIntegralFibresTeaching.nonzeroBaseMultipleByCancelling)]
  let allowedAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  for (oldName, newName) in pairs do
    unless env.getModuleIdxFor? oldName == some originalIndex &&
        env.getModuleIdxFor? newName == some teachingIndex do
      throwError "Unexpected module origins: {oldName}, {newName}"
    let old ← getConstInfo oldName
    let new ← getConstInfo newName
    unless old.isTheorem && new.isTheorem &&
        old.levelParams.length == new.levelParams.length &&
        binderModes old.type == binderModes new.type do
      throwError "The source and teaching theorem have different binders: {newName}"
    let newType := new.type.instantiateLevelParams new.levelParams (old.levelParams.map Level.param)
    unless ← liftTermElabM (Lean.Meta.withTransparency .all (Lean.Meta.isDefEq old.type newType)) do
      throwError "Exact original type mismatch: {oldName}, {newName}"
    for name in [oldName, newName] do
      let axioms ← collectAxioms name
      unless axioms.all allowedAxioms.contains do
        throwError "Unexpected axioms in {name}: {axioms}"
    logInfo m!"Exact original type, binder modes, and standard axioms: {newName}"
  logInfo "The teaching imports do not depend on the reading edition."

end FiniteIntegralFibresReplay
