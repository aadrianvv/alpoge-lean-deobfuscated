module

import P.Consequences.F.FrickeSeriesAndCoefficientSubgroups
import all P.Consequences.C.CyclotomicIntegersFrobeniusCongruence
import all Notes.CyclotomicFrobeniusCongruence.Proof
meta import Lean

namespace CyclotomicFrobeniusCongruenceReplay

open Lean
meta section

private def binderModes : Expr → List BinderInfo
  | .forallE _ _ body mode => mode :: binderModes body
  | _ => []

/-- A module imported before the original cannot depend on the original. -/
private partial def oldModulePath (env : Environment) (source : ModuleIdx)
    (pending : List (Name × List Name)) (seen : NameSet) :
    Except String (Option (List Name)) := do
  match pending with
  | [] => return none
  | (declaration, parents) :: rest =>
    let path := declaration :: parents
    let owner := env.getModuleIdxFor? declaration
    if owner.any (fun idx => idx.toNat == source.toNat) then
      return some path.reverse
    if seen.contains declaration || owner.any (fun idx => decide (idx.toNat < source.toNat)) then
      return ← oldModulePath env source rest seen
    let some info := env.checked.get.find? declaration
      | throw s!"Missing kernel declaration during proof-use audit: {declaration}"
    if let .axiomInfo _ := info then
      throw s!"Cannot inspect dependency at or after the original module: {declaration}"
    let next := info.getUsedConstantsAsSet.toArray.toList.map (fun dependency => (dependency, path))
    oldModulePath env source (next ++ rest) (seen.insert declaration)

/-- Follow proof values only through teaching-owned declarations. This also sees
    a ring hom's additive law when Lean lifts it to a private proof constant. -/
private partial def proofUsesWithin (env : Environment) (isLocal : Name → Bool) (needed : Name)
    (pending : List Name) (seen : NameSet) : Bool :=
  match pending with
  | [] => false
  | name :: rest =>
    if name == needed then true
    else if seen.contains name || !isLocal name then
      proofUsesWithin env isLocal needed rest seen
    else
      let value := match env.checked.get.find? name with
        | some (.thmInfo info) => some info.value
        | some (.defnInfo info) => some info.value
        | _ => none
      let next := value.map (fun v => v.getUsedConstantsAsSet.toArray.toList) |>.getD []
      proofUsesWithin env isLocal needed (next ++ rest) (seen.insert name)

run_cmd do
  let env := (← getEnv).setExporting false
  let source := `P.Consequences.C.CyclotomicIntegersFrobeniusCongruence
  let statements := `P.Consequences.F.FrickeSeriesAndCoefficientSubgroups
  let teaching := `Notes.CyclotomicFrobeniusCongruence.Proof
  let some sourceIndex := env.getModuleIdx? source | throwError "Missing the original module"
  let some teachingIndex := env.getModuleIdx? teaching | throwError "Missing the teaching module"
  unless sourceIndex.toNat < teachingIndex.toNat do
    throwError "Import the original before the teaching module"
  unless (env.getModuleIdx? statements).any (fun idx => decide (idx.toNat < sourceIndex.toNat)) do
    throwError "The original congruence vocabulary must precede the original proof"
  let owns (idx : ModuleIdx) (name : Name) :=
    (env.getModuleIdxFor? name).any (fun owner => owner.toNat == idx.toNat)

  let old := ``ArithmeticResults.cyclotomic_frobenius_congruence
  let readable := ``CyclotomicFrobeniusCongruenceTeaching.cyclotomicFrobeniusCongruence
  unless owns sourceIndex old && owns teachingIndex readable do
    throwError "Wrong source or teaching module for the congruence"
  let some (.thmInfo a) := env.checked.get.find? old
    | throwError "Missing original theorem body"
  let some (.thmInfo b) := env.checked.get.find? readable
    | throwError "Missing readable theorem body"
  unless a.type.eqv b.type && a.levelParams == b.levelParams &&
      binderModes a.type == binderModes b.type do
    throwError "The original and teaching types differ"
  let allowedAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  for declaration in [old, readable] do
    let axioms ← collectAxioms declaration
    let unexpected := axioms.filter (fun axiomName => !(allowedAxioms.contains axiomName))
    unless unexpected.isEmpty do
      throwError "Unexpected axioms in {declaration}: {unexpected}"

  let primePower := mkPrivateNameCore teaching `CyclotomicFrobeniusCongruenceTeaching.primePowerRingHom
  let generator := mkPrivateNameCore teaching `CyclotomicFrobeniusCongruenceTeaching.ringMapsAgreeOnGenerator
  let inputs := [
    (readable, [primePower, generator, ``RingHom.codRestrict,
      ``Ideal.Quotient.eq_zero_iff_dvd]),
    (primePower, [``exists_add_pow_prime_eq]),
    (generator, [``Subring.closure_le, ``RingHom.eqLocus])]
  for (declaration, required) in inputs do
    unless owns teachingIndex declaration do
      throwError "Wrong teaching module for {declaration}"
    for premise in required do
      unless proofUsesWithin env (owns teachingIndex) premise [declaration] {} do
        throwError "{declaration} does not use the intended input {premise}"

  match oldModulePath env sourceIndex [(readable, [])] {} with
  | .error message => throwError "{message}"
  | .ok (some path) => throwError "The teaching proof uses the original proof module: {path}"
  | .ok none => logInfo "Exact original type; quotient and generator steps checked; original proof module isolated."

end
end CyclotomicFrobeniusCongruenceReplay
