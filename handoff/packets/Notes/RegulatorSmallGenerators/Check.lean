import P.Heights.Q.QuadraticPolarizationAndSmallGenerators
import Notes.RegulatorSmallGenerators.Proof
import Lean

namespace RegulatorSmallGeneratorsReplay

open RegulatorSmallGeneratorsTeaching

set_option smartUnfolding false in
example : (type_of% @CanonicalHeights2.P.QuadraticForm2.exists_biadditive_polarization) =
    (type_of% @existsBiadditivePolarization) := rfl
set_option smartUnfolding false in
example : (type_of% @CanonicalHeights2.P.QuadraticForm2.gram_eval_eq_quadratic_sum) =
    (type_of% @gramFormEvaluatesHeight) := rfl
set_option smartUnfolding false in
example : (type_of% @CanonicalHeights2.P.QuadraticForm2.linear_combination_not_torsion) =
    (type_of% @nonzeroCombinationIsNontorsion) := rfl
set_option smartUnfolding false in
example : (type_of% @CanonicalHeights2.P.QuadraticForm2.fin) =
    (type_of% @regulatorAndGeneratorsFromRows) := rfl
set_option smartUnfolding false in
example : (type_of% @CanonicalHeights2.P.reg2) =
    (type_of% @regulatorSmallGenerators) := rfl
set_option smartUnfolding false in
example : @CanonicalHeights2.heightPairingDet = @heightPairingDet := rfl
set_option smartUnfolding false in
example : @CanonicalHeights2.IndependentLatticeVectorBound = @IndependentLatticeVectorBound := rfl
set_option smartUnfolding false in
example : @CanonicalHeights2.GramDeterminantAndGenerationBounds = @GramDeterminantAndGenerationBounds := rfl

open Lean Meta
meta section

/-- Some original types are named propositions. Compare the binder modes after reducing them. -/
private def binderModes (type : Expr) : MetaM (List BinderInfo) :=
  forallTelescopeReducing type fun parameters _ =>
    parameters.toList.mapM fun parameter => return (← parameter.fvarId!.getDecl).binderInfo

private partial def originalPath (env : Environment) (originals : List ModuleIdx)
    (firstOriginal : Nat) (pending : List (Name × List Name)) (seen : NameSet) :
    Except String (Option (List Name)) := do
  match pending with
  | [] => return none
  | (declaration, parents) :: rest =>
    let path := declaration :: parents
    let owner := env.getModuleIdxFor? declaration
    if owner.any (fun idx => originals.any fun source => idx.toNat == source.toNat) then
      return some path.reverse
    if seen.contains declaration || owner.any (fun idx => decide (idx.toNat < firstOriginal)) then
      return ← originalPath env originals firstOriginal rest seen
    let some info := env.checked.get.find? declaration
      | throw s!"Missing kernel declaration during proof audit: {declaration}"
    if let .axiomInfo _ := info then
      unless [``propext, ``Classical.choice, ``Quot.sound].contains declaration do
        throw s!"Unexpected opaque proof dependency: {declaration}"
    let next := info.getUsedConstantsAsSet.toArray.toList.map (fun dependency => (dependency, path))
    originalPath env originals firstOriginal (next ++ rest) (seen.insert declaration)

set_option maxHeartbeats 6000000 in
run_cmd do
  let env := (← getEnv).setExporting false
  let source := `P.Heights.Q.QuadraticPolarizationAndSmallGenerators
  let spec := `P.Heights.C.CanonicalHeightModelsAndEffectiveBounds
  let teaching := `Notes.RegulatorSmallGenerators.Proof
  let some sourceIndex := env.getModuleIdx? source | throwError "Missing the original proof module"
  let some specIndex := env.getModuleIdx? spec | throwError "Missing the original regulator definitions"
  let some teachingIndex := env.getModuleIdx? teaching | throwError "Missing the teaching module"
  unless specIndex.toNat < sourceIndex.toNat && sourceIndex.toNat < teachingIndex.toNat do
    throwError "Import the original before the teaching module"
  let owns (idx : ModuleIdx) (name : Name) :=
    (env.getModuleIdxFor? name).any (fun owner => owner.toNat == idx.toNat)
  let defs := [
    (``CanonicalHeights2.heightPairingDet, ``heightPairingDet),
    (``CanonicalHeights2.IndependentLatticeVectorBound, ``IndependentLatticeVectorBound),
    (``CanonicalHeights2.GramDeterminantAndGenerationBounds, ``GramDeterminantAndGenerationBounds)]
  for (old, readable) in defs do
    unless owns specIndex old && owns teachingIndex readable do
      throwError "Wrong source for a regulator definition"
  let polarization := ``existsBiadditivePolarization
  let gramEvaluation := ``gramFormEvaluatesHeight
  let nontorsion := ``nonzeroCombinationIsNontorsion
  let fromRows := ``regulatorAndGeneratorsFromRows
  let regulator := ``regulatorSmallGenerators
  let midpoint := mkPrivateNameCore teaching `RegulatorSmallGeneratorsTeaching.polarizationMidpoint
  let adjugate := mkPrivateNameCore teaching `RegulatorSmallGeneratorsTeaching.adjugateRecoversGenerators
  let pairs := [
    (``CanonicalHeights2.P.QuadraticForm2.exists_biadditive_polarization, polarization),
    (``CanonicalHeights2.P.QuadraticForm2.gram_eval_eq_quadratic_sum, gramEvaluation),
    (``CanonicalHeights2.P.QuadraticForm2.linear_combination_not_torsion, nontorsion),
    (``CanonicalHeights2.P.QuadraticForm2.fin, fromRows), (``CanonicalHeights2.P.reg2, regulator)]
  let allowedAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  for (old, readable) in pairs do
    unless owns sourceIndex old && owns teachingIndex readable do
      throwError "Wrong source or teaching module for {old} / {readable}"
    let some (.thmInfo a) := env.checked.get.find? old
      | throwError "Missing original theorem: {old}"
    let some (.thmInfo b) := env.checked.get.find? readable
      | throwError "Missing teaching theorem: {readable}"
    let (aModes, bModes) ← Lean.Elab.Command.liftTermElabM do
      return (← binderModes a.type, ← binderModes b.type)
    unless a.levelParams == b.levelParams && aModes == bModes do
      throwError "Wrong universe parameters or binder modes for {readable}"
    unless a.type.eqv b.type do
      logInfo m!"Structural type shape differs for {readable}; the kernel equality proved above still holds."
    for declaration in [old, readable] do
      let extra := (← collectAxioms declaration).filter (fun axiomName => !(allowedAxioms.contains axiomName))
      unless extra.isEmpty do
        throwError "Unexpected axioms in {declaration}: {extra}"
  let inputs := [
    (polarization, [midpoint]), (gramEvaluation, [polarization]),
    (nontorsion, [``Fintype.linearIndependent_iff]), (adjugate, [``Matrix.adjugate_mul]),
    (fromRows, [adjugate, ``Finset.mul_prod_erase, ``Int.sign_mul_self_eq_natAbs]),
    (regulator, [gramEvaluation, nontorsion, fromRows])]
  for (proof, required) in inputs do
    unless owns teachingIndex proof do
      throwError "Wrong teaching module for {proof}"
    let some (.thmInfo info) := env.checked.get.find? proof
      | throwError "Missing teaching proof body: {proof}"
    let used := info.value.getUsedConstantsAsSet
    for declaration in required do
      unless used.contains declaration do
        throwError "Missing intended proof dependency {declaration} in {proof}"
  let some (.thmInfo info) := env.checked.get.find? regulator
    | throwError "Could not read the regulator proof"
  let .lam _ _ body _ := info.value | throwError "The regulator proof should take its stated lattice premise"
  unless body.hasLooseBVar 0 do
    throwError "The regulator proof no longer uses the independent-vector bound"
  let roots := pairs.map fun (_, readable) => (readable, [])
  match originalPath env [sourceIndex, specIndex] specIndex.toNat roots {} with
  | .error message => throwError "{message}"
  | .ok (some path) => throwError "Readable proof uses an original proof module: {path}"
  | .ok none => logInfo "Five exact original types, three definition values, and the Gram/adjugate proof steps checked."

end
end RegulatorSmallGeneratorsReplay
