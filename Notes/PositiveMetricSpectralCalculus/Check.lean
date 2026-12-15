import P.PureShimura.S.SpectralCalculusForQSymmetricMatrices
import Notes.PositiveMetricSpectralCalculus.Proof
import Lean

namespace PositiveMetricSpectralCalculusReplay

open PositiveMetricSpectralCalculusTeaching PureShimura2.L

set_option smartUnfolding false in
example :
    (type_of% @diagonalizeInPositiveMetric) =
      (type_of% @exists_simultaneous_diagonalization4) := rfl
set_option smartUnfolding false in
example :
    (type_of% @functionalCalculusInPositiveMetric) =
      (type_of% @nonempty_of_posDef_selfAdjoint) := rfl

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
  let original := `P.PureShimura.S.SpectralCalculusForQSymmetricMatrices
  let teaching := `Notes.PositiveMetricSpectralCalculus.Proof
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
  -- The second statement retains the original interface but not any of its proofs.
  let bundle : List Name := [``PureShimura2.L.RestIndex, ``PureShimura2.L.RestIndex.mk]
  for declaration in bundle do
    unless isOriginal declaration do
      throwError "Unexpected owner for retained structure declaration {declaration}"
  let forbidden (decl : Name) := isOriginal decl && !(bundle.contains decl)
  -- Modules imported earlier cannot contain references to the original proof module.
  let canPrune (decl : Name) :=
    (env.getModuleIdxFor? decl).any (fun owner => decide (owner.toNat < originalIndex.toNat))

  let diagonal := ``diagonalizeInPositiveMetric
  let calculus := ``functionalCalculusInPositiveMetric
  let pairs := [(``exists_simultaneous_diagonalization4, diagonal),
    (``nonempty_of_posDef_selfAdjoint, calculus)]
  let allowedAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  for (old, readable) in pairs do
    unless isOriginal old && isTeaching readable do
      throwError "Wrong source or teaching module for {old} / {readable}"
    let some (.thmInfo a) := env.checked.get.find? old
      | throwError "Missing original theorem {old}"
    let some (.thmInfo b) := env.checked.get.find? readable
      | throwError "Missing rewritten theorem {readable}"
    unless a.type.eqv b.type && a.levelParams == b.levelParams &&
        binderModes a.type == binderModes b.type do
      throwError "The original and teaching types differ for {readable}"
    for declaration in [old, readable] do
      let axioms ← collectAxioms declaration
      let unexpected := axioms.filter (fun axiomName => !(allowedAxioms.contains axiomName))
      unless unexpected.isEmpty do
        throwError "Unexpected axioms in {declaration}: {unexpected}"

  let proofSteps := [(diagonal, [``CFC.sqrt_mul_sqrt_self, ``Matrix.IsHermitian.spectral_theorem]),
    (calculus, [diagonal, ``AlgHom.ofLinearMap, ``Matrix.PosDef.conjTranspose_mul_mul_same,
      ``Matrix.exp_conj, ``Matrix.trace_diagonal])]
  for (declaration, required) in proofSteps do
    let some (.thmInfo result) := env.checked.get.find? declaration
      | throwError "Missing teaching proof body {declaration}"
    let dependencies := result.value.getUsedConstantsAsSet
    for step in required do
      unless dependencies.contains step do
        throwError "The proof {declaration} does not use the intended step {step}"

  match originalPath env isOriginal canPrune [(diagonal, [])] {} with
  | .error message => throwError "{message}"
  | .ok (some path) => throwError "The diagonalization reaches its original source module: {path}"
  | .ok none => pure ()

  match originalPath env forbidden canPrune [(calculus, [])] {} with
  | .error message => throwError "{message}"
  | .ok (some path) => throwError "The rewrite uses original material beyond the retained interface: {path}"
  | .ok none => logInfo "Two exact original types; named proof steps checked; only the original bundle retained."

end PositiveMetricSpectralCalculusReplay
