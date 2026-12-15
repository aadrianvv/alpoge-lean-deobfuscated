import P.Roth.C.CubicDegreeConstant
import SkolemZero.CubicDiscriminantCoefficient
import Mathlib.Tactic.Ring
import Lean

/-!
Compare the P.M83133 definition and the P.M59839 computability theorem.
The original computability proof is replayed verbatim here, avoiding
the many unrelated inputs of its enclosing assembly module.
-/

namespace CubicCoefficientComparison

open ArithmeticCore.Roth2.Subspace2

-- Edition/P/Roth/C/ComputableSkolemZeroSets.lean, lines 20–23.
-- This is the unchanged P.M59839 proof in the comparison namespace.
private theorem cube_bound_computable : Computable fun q : ℕ × ℕ => cubicDegreeBound q.1 q.2 :=
  (Primrec.nat_mul.to_comp.comp (Computable.const 2)
    (Primrec.nat_mul.to_comp.comp (Primrec.nat_mul.to_comp.comp Computable.snd Computable.snd)
      Computable.snd)).of_eq fun p => by simp only [cubicDegreeBound]; ring

set_option smartUnfolding false in
example : cubicDegreeBound = SkolemZeroTeaching.cubicDiscriminantCoefficient := rfl

example (generatorCount : ℕ) :
    SkolemZeroTeaching.cubicDiscriminantCoefficient generatorCount 3 = 54 := rfl

open Lean Elab Command in
set_option smartUnfolding false in
run_cmd do
  let env ← getEnv
  let some formulaModule := env.getModuleIdx? `P.Roth.C.CubicDegreeConstant
    | throwError "Missing the original P.M83133 definition"
  let some teachingModule := env.getModuleIdx? `SkolemZero.CubicDiscriminantCoefficient
    | throwError "Missing the cubic coefficient teaching module"
  unless (env.getModuleIdx? `P.Roth.C.ComputableSkolemZeroSets).isNone &&
      (env.getModuleIdx? `P.Roth.D.DiscriminantBoundFromFieldGenerators).isNone do
    throwError "This comparison must not import the Skolem assembly or discriminant validity proof"
  let original := ``cube_bound_computable
  let teaching := ``SkolemZeroTeaching.computableCubicDiscriminantCoefficient
  let formula := ``SkolemZeroTeaching.cubicDiscriminantCoefficient
  unless env.getModuleIdxFor? teaching == some teachingModule &&
      env.getModuleIdxFor? formula == some teachingModule do
    throwError "Unexpected origin for the teaching definition or theorem"
  let oldInfo ← getConstInfo original
  let newInfo ← getConstInfo teaching
  unless oldInfo.isTheorem && newInfo.isTheorem do
    throwError "Both computability declarations must be theorems"
  let sameType ← liftTermElabM do
    Lean.Meta.withTransparency .all <| Lean.Meta.isDefEq oldInfo.type newInfo.type
  unless sameType do
    throwError "The full P.M59839 computability type changed"
  let allowedAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  for declaration in [``cubicDegreeBound, formula, original, teaching] do
    let axioms ← collectAxioms declaration
    let extra := axioms.filter fun axiomName => !(allowedAxioms.contains axiomName)
    unless extra.isEmpty do
      throwError "Unexpected axioms in {declaration}: {extra}"
    logInfo m!"{declaration}: axioms {axioms}"

  let mut seen : NameSet := {}
  let mut pending := #[formula, teaching]
  while !pending.isEmpty do
    let name := pending.back!
    pending := pending.pop
    unless seen.contains name do
      seen := seen.insert name
      if name == original || env.getModuleIdxFor? name == some formulaModule then
        throwError "The teaching passage delegates to the original {name}"
      let some info := env.find? name | throwError "Could not inspect dependency {name}"
      for dependency in info.getUsedConstantsAsSet do
        unless seen.contains dependency do
          pending := pending.push dependency
  logInfo "Exact original coefficient and computability type, with independent teaching proof"

end CubicCoefficientComparison
