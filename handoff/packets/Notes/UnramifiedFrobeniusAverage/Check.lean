module

import all P.Zeta.P.PrimesAboveIntegersAndGaloisInvariance
import all P.Zeta.R.RationalPrimeNormsAndDiscriminantFiniteness
import all P.Zeta.U.UnramifiedFrobeniusPowerUniqueness
import all P.Zeta.U.UnramifiedFrobeniusShareAverageIdentity
import all Notes.UnramifiedFrobeniusAverage.Proof
meta import Lean

namespace UnramifiedFrobeniusAverageReplay

open Lean
open ZetaTheory ZetaTheory.LocalFactors ZetaTheory.LocalFactors.CharacterMap
open ZetaTheory.LocalFactors.CharacterMap.Chebotarev2
open UnramifiedFrobeniusAverage

meta section

private def binderModes : Expr → List BinderInfo
  | .forallE _ _ body mode => mode :: binderModes body
  | _ => []

private def userName (name : Name) : Name := (privateToUserName? name).getD name

/-- Neither archived proof module may occur anywhere in the new proofs. -/
private partial def proofInputs (env : Environment) (firstOriginal otherOriginal : ModuleIdx)
    (pending : List (Name × List Name)) (seen : NameSet) : Except String NameSet := do
  match pending with
  | [] => return seen
  | (declaration, parents) :: rest =>
    let path := declaration :: parents
    let owner := env.getModuleIdxFor? declaration
    if owner.any (fun idx => idx.toNat == firstOriginal.toNat || idx.toNat == otherOriginal.toNat) then
      throw s!"The teaching proof uses an original proof module: {path.reverse}"
    if seen.contains declaration then
      return ← proofInputs env firstOriginal otherOriginal rest seen
    let visited := seen.insert declaration
    -- Earlier immutable imports cannot use either original proof module.
    if owner.any (fun idx => decide (idx.toNat < firstOriginal.toNat)) then
      return ← proofInputs env firstOriginal otherOriginal rest visited
    let some info := env.checked.get.find? declaration
      | throw s!"Missing kernel declaration during proof audit: {declaration}"
    if let .axiomInfo _ := info then
      throw s!"Cannot inspect dependency at or after the first original module: {declaration}"
    let next := info.getUsedConstantsAsSet.toArray.toList.map (fun dependency => (dependency, path))
    proofInputs env firstOriginal otherOriginal (next ++ rest) visited

run_cmd do
  let env := (← getEnv).setExporting false
  let oldPower := `P.Zeta.U.UnramifiedFrobeniusPowerUniqueness
  let oldAverage := `P.Zeta.U.UnramifiedFrobeniusShareAverageIdentity
  let teaching := `Notes.UnramifiedFrobeniusAverage.Proof
  let some powerIndex := env.getModuleIdx? oldPower | throwError "Missing the original power module"
  let some averageIndex := env.getModuleIdx? oldAverage | throwError "Missing the original average module"
  let some teachingIndex := env.getModuleIdx? teaching | throwError "Missing the teaching module"
  unless powerIndex.toNat < averageIndex.toNat && averageIndex.toNat < teachingIndex.toNat do
    throwError "Import both original modules before the teaching module"
  for (definition, owner) in [(``ZeroEstimates.frobeniusShare, `P.ZeroEstimates.F.FrobeniusSharesAndKernelPrimeSums),
      (``frobeniusPrimePairs, `P.Zeta.A.ArtinLogSeriesData),
      (``averageFrobeniusValue, `P.Zeta.A.ArtinLogSeriesData),
      (``exists_arith_frob_at_of_mem_primes_over, `P.Zeta.P.PrimesAboveIntegersAndGaloisInvariance),
      (``abs_norm_prime_rat, `P.Zeta.R.RationalPrimeNormsAndDiscriminantFiniteness)] do
    let some index := env.getModuleIdx? owner | throwError "Missing retained input module {owner}"
    unless (env.getModuleIdxFor? definition).any (fun idx => idx.toNat == index.toNat) do
      throwError "Wrong retained input owner for {definition}"

  let declarations := [(``LocalCase.unramified_frob_pow_congr_iff, ``frobeniusPowerUnique, powerIndex),
    (``sum_frobeniusShare_mul_eq_average, ``shareWeightedPowerAverage, averageIndex)]
  let allowedAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  for (old, readable, sourceIndex) in declarations do
    unless (env.getModuleIdxFor? old).any (fun idx => idx.toNat == sourceIndex.toNat) do
      throwError "Wrong source module for {old}"
    unless (env.getModuleIdxFor? readable).any (fun idx => idx.toNat == teachingIndex.toNat) do
      throwError "Wrong teaching module for {readable}"
    let some (.thmInfo a) := env.checked.get.find? old
      | throwError "Missing original theorem: {old}"
    let some (.thmInfo b) := env.checked.get.find? readable
      | throwError "Missing teaching theorem: {readable}"
    unless a.levelParams == b.levelParams && binderModes a.type == binderModes b.type do
      throwError "The original and teaching declaration binders differ for {readable}"
    match Lean.Kernel.isDefEq env {} a.type b.type with
    | .ok true => pure ()
    | _ => throwError "Kernel type mismatch for {readable}: {a.type} versus {b.type}"
    for declaration in [old, readable] do
      let extra := (← collectAxioms declaration).filter (fun n => !(allowedAxioms.contains n))
      unless extra.isEmpty do throwError "Unexpected axioms in {declaration}: {extra}"

  for (declaration, required) in
      [(``frobeniusPowerUnique, [`UnramifiedFrobeniusAverage.iterateResiduePower,
         `UnramifiedFrobeniusAverage.residueActionOfQuotient,
         `UnramifiedFrobeniusAverage.identityFromTrivialResidue]),
       (``shareWeightedPowerAverage, [`UnramifiedFrobeniusAverage.primePairEquiv,
         `UnramifiedFrobeniusAverage.shareFromPrimeFibre, `UnramifiedFrobeniusAverage.sumByLabelFibre,
         ``Nat.card_congr, ``finsum_comp_equiv])] do
    let some (.thmInfo info) := env.checked.get.find? declaration
      | throwError "Missing teaching proof: {declaration}"
    let direct := info.value.getUsedConstantsAsSet.toArray.map userName
    for step in required do
      unless direct.contains step do throwError "Missing {step} in the value of {declaration}"

  -- Audit the average from its own root: the new uniqueness proof is an
  -- actual dependency, not just another theorem checked next to it.
  let inputs ← match proofInputs env powerIndex averageIndex [(``shareWeightedPowerAverage, [])] {} with
    | .error msg => throwError "{msg}"
    | .ok inputs => pure inputs
  let normalizedInputs := inputs.toArray.map userName
  for step in [``frobeniusPowerUnique, ``AlgHom.IsArithFrobAt.eq_of_isUnramifiedAt,
      ``IsFractionRing.ringHom_ext, ``Finset.sum_fiberwise] do
    unless normalizedInputs.contains step do throwError "Missing reduction or counting step {step}"
  logInfo "Two exact original types and retained owners; actual reduction and fibre proof; no archived proof module."

end

end UnramifiedFrobeniusAverageReplay
