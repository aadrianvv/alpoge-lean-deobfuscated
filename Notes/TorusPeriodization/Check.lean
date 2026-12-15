import P.Analytic.T.TorusFourierCoefficients
import Notes.TorusPeriodization.Proof
import Lean

namespace TorusPeriodizationReplay

open Lean Lean.Elab.Command
open Deduction2.HeckeAnalysis.FourierTransform2 TorusPeriodizationTeaching

private def binderModes : Expr → List BinderInfo
  | .forallE _ _ body mode => mode :: binderModes body
  | _ => []

private def theoremInfo (env : Environment) (declaration : Name) : CommandElabM TheoremVal := do
  let some (.thmInfo info) := env.checked.get.find? declaration
    | throwError "Missing theorem body: {declaration}"
  return info

/-- Find an actual declaration by its exposed or private user-facing name in a proof body. -/
private def proofInput (env : Environment) (declaration expected : Name) : CommandElabM Name := do
  let info ← theoremInfo env declaration
  let inputs := info.value.getUsedConstantsAsSet.toArray.filter fun name =>
    (privateToUserName? name).getD name == expected
  match inputs.toList with
  | [name] => return name
  | _ => throwError "Expected one direct proof input {expected} in {declaration}, got {inputs}"

/-- Check full closed types by a kernel-checked reflexivity proof; do not compare only the goals. -/
private def compareTypes (env : Environment) (old readable : Name) : CommandElabM Unit := do
  let a ← theoremInfo env old
  let b ← theoremInfo env readable
  unless a.levelParams == b.levelParams && binderModes a.type == binderModes b.type do
    throwError "The universe parameters or binder modes differ for {readable}"
  -- At shared universe parameters, ask the kernel to check Eq.refl a.type
  -- at the expected type a.type = b.type, then discard the extended environment.
  let equality := mkApp3 (mkConst ``Eq [1]) (mkSort 0) a.type b.type
  let reflexivity := mkApp2 (mkConst ``Eq.refl [1]) (mkSort 0) a.type
  let witness : Declaration := .thmDecl {
    name := readable ++ `sameTypeAsOriginal
    levelParams := a.levelParams
    type := equality
    value := reflexivity
  }
  match env.unlockAsync.addDeclCore 200000 1024 witness none (doCheck := true) with
  | .ok _ => pure ()
  | .error _ => throwError "Kernel reflexivity failed: {a.type} versus {b.type}"
  let allowedAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  for d in [old, readable] do
    let extra := (← collectAxioms d).filter (fun a => !(allowedAxioms.contains a))
    unless extra.isEmpty do throwError "Unexpected axioms in {d}: {extra}"

/-- Reject uses of any declaration from the old proof module, including via local helpers. -/
private partial def noSourceDependency (env : Environment) (source : ModuleIdx)
    (todo : List Name) (seen : NameSet := {}) : Except String Unit := do
  match todo with
  | [] => pure ()
  | name :: rest =>
    let owner := env.getModuleIdxFor? name
    if owner.any (fun m => m.toNat == source.toNat) then
      throw s!"Original proof-module dependency: {name}"
    if seen.contains name then
      return ← noSourceDependency env source rest seen
    let visited := seen.insert name
    -- A strictly earlier module cannot depend on the original.
    if owner.any (fun m => decide (m.toNat < source.toNat)) then
      return ← noSourceDependency env source rest visited
    let some info := env.checked.get.find? name
      | throw s!"Missing kernel declaration during proof audit: {name}"
    if let .axiomInfo _ := info then
      throw s!"Cannot inspect dependency at or after the original module: {name}"
    noSourceDependency env source (info.getUsedConstantsAsSet.toArray.toList ++ rest) visited

run_cmd do
  let env := (← getEnv).setExporting false
  let some original := env.getModuleIdx? `P.Analytic.T.TorusFourierCoefficients
    | throwError "Missing the original module"
  let some teaching := env.getModuleIdx? `Notes.TorusPeriodization.Proof
    | throwError "Missing the teaching module"
  unless original.toNat < teaching.toNat do
    throwError "Import the original before the teaching module"
  let old := ``fourierCoeff_periodization_eq_integral
  let readable := ``fourierCoefficientOfPeriodization
  let oldCube ← proofInput env old `Deduction2.HeckeAnalysis.FourierTransform2.hasSum_integral_unit_cube_translates
  let newCube ← proofInput env readable `TorusPeriodizationTeaching.integralUnfoldsOverUnitCubes
  let oldCeil ← proofInput env oldCube `Deduction2.HeckeAnalysis.FourierTransform2.mem_Ioc_iff_ceil_eq
  let newCeil ← proofInput env newCube `TorusPeriodizationTeaching.memLatticeInterval_iff_ceil
  for (a, b) in [(old, readable), (oldCube, newCube), (oldCeil, newCeil)] do
    unless env.getModuleIdxFor? a == some original && env.getModuleIdxFor? b == some teaching do
      throwError "The theorem origins differ: {a} versus {b}"
    compareTypes env a b
  let phase ← proofInput env readable `TorusPeriodizationTeaching.integerShiftPreservesPhase
  let _ ← proofInput env phase ``Complex.exp_int_mul_two_pi_mul_I
  let _ ← proofInput env newCube ``MeasureTheory.hasSum_integral_iUnion
  let _ ← proofInput env newCube ``MeasureTheory.MeasurePreserving.setIntegral_preimage_emb
  let _ ← proofInput env readable ``MeasureTheory.integral_tsum_of_summable_integral_norm
  match noSourceDependency env original [readable, newCube, newCeil] with
  | .ok () => logInfo "Three original types checked by reflexivity; actual cube, phase and integral-sum steps used."
  | .error msg => throwError "{msg}"

end TorusPeriodizationReplay
