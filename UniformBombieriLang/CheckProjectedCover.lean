import P.UniformPoints.C.CutOutSetsDescentAndProjection
import UniformBombieriLang.ProjectedCover
import Lean

/-!
Compare the exact conditional assembly. Require the decoder, linear
pullback, and projection proof; do not delegate to the reversible proofs
or use the separate product-separator theorem.
-/

set_option smartUnfolding false in
example :
    (type_of% @ProjectedCover.pushCoverToExtensionPoints) =
      (type_of% @UniformPoints2.ValuationDerivation.Y.push) := rfl

open Lean in
set_option maxHeartbeats 6000000 in
run_cmd do
  let env ← getEnv
  let teaching := ``ProjectedCover.pushCoverToExtensionPoints
  let reversible := ``UniformPoints2.ValuationDerivation.Y.push
  let oldGeneric := ``UniformBounds2.genericPoint4.gen
  unless (← getConstInfo teaching).isTheorem do
    throwError "{teaching} is not a theorem"
  let some teachingModule := env.getModuleIdxFor? teaching
    | throwError "Could not locate the imported teaching module"
  let some reversibleModule := env.getModuleIdxFor? reversible
    | throwError "Could not locate the imported reversible cover module"
  let some oldGenericModule := env.getModuleIdxFor? oldGeneric
    | throwError "Could not locate the imported reversible generic-point module"

  let mut seen : NameSet := {}
  let mut pending : Array Name := #[teaching]
  let mut usedInverseCutOut := false
  while !pending.isEmpty do
    let name := pending.back!
    pending := pending.pop
    unless seen.contains name do
      seen := seen.insert name
      let origin := env.getModuleIdxFor? name
      if origin == some reversibleModule || origin == some oldGenericModule then
        throwError "Teaching proof delegates to a reversible proof module: {name}"
      if name == ``CoveredSetSeparator.existsSeparatorFromBoundedCover then
        throwError "The cover assembly should not use the subsequent separator theorem"
      if origin == some teachingModule &&
          privateToUserName name == `ProjectedCover.cutOutLinearPreimage then
        usedInverseCutOut := true
      if let some info := env.find? name then
        for dependency in info.getUsedConstantsAsSet do
          unless seen.contains dependency do
            pending := pending.push dependency
  unless usedInverseCutOut &&
      seen.contains ``LinearBasisDescent.existsPaddedLinearDecoder &&
      seen.contains ``LinearPolynomialPullback.existsLinearPullback &&
      seen.contains ``ProjectionDominance.irreducibleImageAndDominance do
    throwError "Missing the decoder, inverse-image cutout, linear pullback, or projection"

  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let axioms ← collectAxioms teaching
  let extra := axioms.filter fun axiomName => !(allowed.contains axiomName)
  unless extra.isEmpty do
    throwError "Unexpected axioms in {teaching}: {extra}"
  logInfo m!"Checked {teaching}: unchanged type, isolated proof, axioms {axioms}"
