import P.Analytic.C.ComplexPlaneGaussianFourier
import Notes.ComplexGaussianFourier.Proof
import Lean

namespace ComplexGaussianFourierReplay

open ComplexGaussianFourierTeaching Deduction2.HeckeAnalysis.FourierTransform2

set_option smartUnfolding false in
example :
    (type_of% @gaussianWithBilinearPhaseIntegrable) =
      (type_of% @integrable_complex_gaussian_phase) := rfl
set_option smartUnfolding false in
example :
    (type_of% @integralGaussianWithBilinearPhase) =
      (type_of% @integral_complex_gaussian_phase) := rfl

open Lean

private def binderModes : Expr → List BinderInfo
  | .forallE _ _ body mode => mode :: binderModes body
  | _ => []

private partial def originalPath (env : Environment) (isOriginal canPrune : Name → Bool)
    (todo : List (Name × List Name)) (seen : NameSet) : Except String (Option (List Name)) := do
  match todo with
  | [] => return none
  | (declaration, parents) :: rest =>
    let path := declaration :: parents
    if isOriginal declaration then
      return some path.reverse
    if seen.contains declaration || canPrune declaration then
      return ← originalPath env isOriginal canPrune rest seen
    let some info := env.checked.get.find? declaration
      | throw s!"Missing kernel declaration during proof-use audit: {declaration}"
    if let .axiomInfo _ := info then
      unless [``propext, ``Classical.choice, ``Quot.sound].contains declaration do
        throw s!"Unexpected opaque proof dependency: {declaration}"
    let next := info.getUsedConstantsAsSet.toArray.toList.map (fun dependency => (dependency, path))
    originalPath env isOriginal canPrune (next ++ rest) (seen.insert declaration)

run_cmd do
  let env := (← getEnv).setExporting false
  let original := `P.Analytic.C.ComplexPlaneGaussianFourier
  let teaching := `Notes.ComplexGaussianFourier.Proof
  let some originalIndex := env.getModuleIdx? original
    | throwError "Missing the original reading-edition module"
  let some teachingIndex := env.getModuleIdx? teaching
    | throwError "Missing the teaching module"
  unless originalIndex.toNat < teachingIndex.toNat do
    throwError "Import the original before the teaching module"
  let hasOwner (idx : ModuleIdx) (decl : Name) :=
    (env.getModuleIdxFor? decl).any (fun owner => owner.toNat == idx.toNat)
  let isOriginal := hasOwner originalIndex
  let isTeaching := hasOwner teachingIndex
  -- Modules imported earlier cannot contain references to the original proof module.
  let canPrune (decl : Name) :=
    (env.getModuleIdxFor? decl).any (fun owner => decide (owner.toNat < originalIndex.toNat))

  let integrable := ``gaussianWithBilinearPhaseIntegrable
  let integral := ``integralGaussianWithBilinearPhase
  let pairs := [(``integrable_complex_gaussian_phase, integrable),
    (``integral_complex_gaussian_phase, integral)]
  let allowedAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  for (old, readable) in pairs do
    unless isOriginal old && isTeaching readable do
      throwError "Wrong source or teaching module for {old} / {readable}"
    let some (.thmInfo a) := env.checked.get.find? old
      | throwError "Missing original theorem {old}"
    let some (.thmInfo b) := env.checked.get.find? readable
      | throwError "Missing rewritten theorem {readable}"
    unless a.levelParams == b.levelParams && binderModes a.type == binderModes b.type do
      throwError "The original and teaching universe levels or binder modes differ for {readable}"
    -- Kernel conversion of the exact theorem types is required by the rfl checks above.
    unless a.type.eqv b.type do
      logInfo "The original and teaching types differ syntactically; the kernel equality check is required above."
    for declaration in [old, readable] do
      let axioms ← collectAxioms declaration
      let unexpected := axioms.filter (fun axiomName => !(allowedAxioms.contains axiomName))
      unless unexpected.isEmpty do
        throwError "Unexpected axioms in {declaration}: {unexpected}"

  let phase := mkPrivateNameCore teaching `ComplexGaussianFourierTeaching.phaseAsRealInnerProduct
  let width := mkPrivateNameCore teaching `ComplexGaussianFourierTeaching.widthHasPositiveRealPart
  let proofSteps := [(phase, [``Complex.inner, ``Complex.exp_add]),
    (integrable, [phase, width, ``GaussianFourier.integrable_cexp_neg_mul_sq_norm_add]),
    (integral, [phase, width, ``GaussianFourier.integral_cexp_neg_mul_sq_norm_add,
      ``Complex.finrank_real_complex, ``Complex.cpow_one])]
  for (declaration, required) in proofSteps do
    unless isTeaching declaration do
      throwError "Wrong teaching module for {declaration}"
    let some (.thmInfo result) := env.checked.get.find? declaration
      | throwError "Missing teaching proof body {declaration}"
    let dependencies := result.value.getUsedConstantsAsSet
    for step in required do
      unless dependencies.contains step do
        throwError "The proof {declaration} does not use the intended step {step}"

  match originalPath env isOriginal canPrune [(integrable, []), (integral, [])] {} with
  | .error message => throwError "{message}"
  | .ok (some path) => throwError "The teaching proof uses the original proof module: {path}"
  | .ok none => logInfo "Two exact original types; phase and normalization inputs checked; original proof module isolated."

end ComplexGaussianFourierReplay
