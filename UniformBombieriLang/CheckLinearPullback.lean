import P.UniformPoints.C.CutOutSetsDescentAndProjection
import UniformBombieriLang.GenericTuple
import UniformBombieriLang.LinearPullback
import Lean

/-!
Check the exact pullback type and require both degree and evaluation arguments.
The example below checks the next use in the generic-tuple proof.
-/

set_option smartUnfolding false in
example :
    (type_of% @LinearPolynomialPullback.existsLinearPullback) =
      (type_of% @UniformPoints2.ValuationDerivation.Y.exists_linear_pullback_alg) := rfl

open Lean in
set_option maxHeartbeats 4000000 in
run_cmd do
  let env ← getEnv
  let teaching := ``LinearPolynomialPullback.existsLinearPullback
  let reversible := ``UniformPoints2.ValuationDerivation.Y.exists_linear_pullback_alg
  unless (← getConstInfo teaching).isTheorem do
    throwError "{teaching} is not a theorem"
  let some teachingModule := env.getModuleIdxFor? teaching
    | throwError "Could not locate the imported teaching module"
  let some reversibleModule := env.getModuleIdxFor? reversible
    | throwError "Could not locate the imported reversible proof module"

  let mut seen : NameSet := {}
  let mut pending : Array Name := #[teaching]
  let mut usedDegree := false
  let mut usedEvaluation := false
  while !pending.isEmpty do
    let name := pending.back!
    pending := pending.pop
    unless seen.contains name do
      seen := seen.insert name
      let origin := env.getModuleIdxFor? name
      if origin == some reversibleModule then
        throwError "Teaching proof delegates to the reversible proof module: {name}"
      if origin == some teachingModule then
        if privateToUserName name == `LinearPolynomialPullback.degreeOfSubstitutionLe then
          usedDegree := true
        if privateToUserName name == `LinearPolynomialPullback.evaluateCoordinate then
          usedEvaluation := true
      if let some info := env.find? name then
        for dependency in info.getUsedConstantsAsSet do
          unless seen.contains dependency do
            pending := pending.push dependency
  unless usedDegree && usedEvaluation do
    throwError "Missing the degree or evaluation argument"

  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let axioms ← collectAxioms teaching
  let extra := axioms.filter fun axiomName => !(allowed.contains axiomName)
  unless extra.isEmpty do
    throwError "Unexpected axioms in {teaching}: {extra}"
  logInfo m!"Checked {teaching}: unchanged type, isolated proof, axioms {axioms}"

open MvPolynomial in
-- A polynomial vanishes after pulling it back to the generic tuple exactly
-- when it vanishes on the linear image of every point of the family.
example {k : Type} [Field k] {N M : ℕ} (f : (Fin M → k) →ₗ[k] Fin N → k)
    (Z : Set (Fin M → k)) (nonempty : Z.Nonempty)
    (factorTest : ∀ P Q : MvPolynomial (Fin M) k,
      (∀ x ∈ Z, eval x (P * Q) = 0) →
      (∀ x ∈ Z, eval x P = 0) ∨ ∀ x ∈ Z, eval x Q = 0) :
    ∃ (u : MvPolynomial (Fin N) k →ₐ[k] MvPolynomial (Fin M) k)
      (L : Type) (_ : Field L) (_ : Algebra k L) (η : Fin M → L),
      (∀ P, (u P).totalDegree ≤ P.totalDegree) ∧
        ∀ P, aeval η (u P) = 0 ↔ ∀ x ∈ Z, eval (f x) P = 0 := by
  obtain ⟨u, pullback⟩ := LinearPolynomialPullback.existsLinearPullback f
  obtain ⟨L, _, _, η, exactRelations⟩ :=
    GenericTupleTeaching.existsTupleWithExactRelations Z nonempty factorTest
  refine ⟨u, L, inferInstance, inferInstance, η, fun P => (pullback P).1, fun P => ?_⟩
  rw [exactRelations]
  simp only [(pullback P).2]
