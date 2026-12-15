import P.Arithmetic.A.AdjoinRootNormBaseChange
import Notes.AdjoinedRootNorm.NormSpecialization
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Lean

/-! Compare both original types, audit the two key proof steps, and test reduction modulo two. -/

universe u v

set_option smartUnfolding false in
example :
    (type_of% @AdjoinedRootNorm.multiplicationEntry.{u}) =
      (type_of% @ArithmeticCore.D.left_mul_matrix_mk_eq_coeff_mod_by_monic2.{u}) := rfl

set_option smartUnfolding false in
example :
    (type_of% @AdjoinedRootNorm.normCommutesWithMap.{u, v}) =
      (type_of% @ArithmeticCore.D.map_adjoin_root_norm_mk.{u, v}) := rfl

open Polynomial

namespace AdjoinedRootNorm

private noncomputable def quadratic : ℤ[X] := X ^ 2 - C 2
private noncomputable def factor : ℤ[X] := 1 + X
private def reduceTwo : ℤ →+* ZMod 2 := Int.castRingHom (ZMod 2)

private theorem monicQuadratic : quadratic.Monic :=
  monic_X_pow_sub_C 2 (by decide)

private theorem degreeQuadratic : quadratic.degree = 2 := by
  simpa only [quadratic, Nat.cast_ofNat] using degree_X_pow_sub_C (n := 2) (by decide) (2 : ℤ)

private theorem firstRemainder : factor %ₘ quadratic = factor := by
  apply (modByMonic_eq_self_iff monicQuadratic).mpr
  rw [show factor = X + C 1 by simp [factor, add_comm], degree_X_add_C, degreeQuadratic]
  decide

private theorem secondRemainder : (factor * X) %ₘ quadratic = C 2 + X := by
  have split : factor * X = quadratic + (C 2 + X) := by
    unfold factor quadratic
    ring
  rw [split, add_modByMonic, modByMonic_self monicQuadratic, zero_add]
  apply (modByMonic_eq_self_iff monicQuadratic).mpr
  rw [add_comm, degree_X_add_C, degreeQuadratic]
  decide

private theorem integerNorm : Algebra.norm ℤ (AdjoinRoot.mk quadratic factor) = -1 := by
  let matrix := Algebra.leftMulMatrix (AdjoinRoot.powerBasis' monicQuadratic).basis
    (AdjoinRoot.mk quadratic factor)
  let pairIndices : Fin (AdjoinRoot.powerBasis' monicQuadratic).dim ≃ Fin 2 :=
    finCongr (natDegree_X_pow_sub_C (n := 2) (r := (2 : ℤ)))
  have matrixColumns :
      Matrix.reindex pairIndices pairIndices matrix = !![(1 : ℤ), 2; 1, 1] := by
    ext i j
    have row : ((pairIndices.symm i : Fin (AdjoinRoot.powerBasis' monicQuadratic).dim) : ℕ) = i :=
      rfl
    have column :
        ((pairIndices.symm j : Fin (AdjoinRoot.powerBasis' monicQuadratic).dim) : ℕ) = j := rfl
    change matrix (pairIndices.symm i) (pairIndices.symm j) = _
    dsimp only [matrix]
    rw [multiplicationEntry, row, column]
    fin_cases i <;> fin_cases j
    · change ((factor * X ^ 0) %ₘ quadratic).coeff 0 = 1
      rw [pow_zero, mul_one, firstRemainder]
      norm_num [factor, coeff_one]
    · change ((factor * X ^ 1) %ₘ quadratic).coeff 0 = 2
      rw [pow_one, secondRemainder]
      norm_num [coeff_C]
    · change ((factor * X ^ 0) %ₘ quadratic).coeff 1 = 1
      rw [pow_zero, mul_one, firstRemainder]
      norm_num [factor, coeff_one]
    · change ((factor * X ^ 1) %ₘ quadratic).coeff 1 = 1
      rw [pow_one, secondRemainder]
      norm_num [coeff_C]
  calc
    _ = matrix.det := Algebra.norm_eq_matrix_det (AdjoinRoot.powerBasis' monicQuadratic).basis _
    _ = (Matrix.reindex pairIndices pairIndices matrix).det := (Matrix.det_reindex_self _ _).symm
    _ = -1 := by rw [matrixColumns, Matrix.det_fin_two_of]; decide

-- Modulo 2 the defining polynomial becomes X². The specialization
-- is noninjective, and the norm specializes from -1 to 1.
private theorem specializationModuloTwo :
    ¬ Function.Injective reduceTwo ∧
      quadratic.map reduceTwo = (X ^ 2 : (ZMod 2)[X]) ∧
      Algebra.norm (ZMod 2) (AdjoinRoot.mk (X ^ 2 : (ZMod 2)[X]) (1 + X)) = 1 := by
  have twoZero : reduceTwo 2 = 0 := by decide
  have reducedPolynomial : quadratic.map reduceTwo = (X ^ 2 : (ZMod 2)[X]) := by
    rw [quadratic, Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C,
      twoZero, C_0, sub_zero]
  have reducedFactor : factor.map reduceTwo = (1 + X : (ZMod 2)[X]) := by simp [factor]
  refine ⟨?_, reducedPolynomial, ?_⟩
  · intro injective
    have : (2 : ℤ) = 0 := injective (twoZero.trans (map_zero reduceTwo).symm)
    norm_num at this
  · have specialized := normCommutesWithMap reduceTwo monicQuadratic factor
    rw [integerNorm, reducedPolynomial, reducedFactor] at specialized
    exact specialized.symm.trans (by decide)

end AdjoinedRootNorm

open Lean in
set_option maxHeartbeats 6000000 in
run_cmd do
  let env ← getEnv
  let original := ``ArithmeticCore.D.map_adjoin_root_norm_mk
  let some oldModule := env.getModuleIdxFor? original
    | throwError "Could not locate the imported Edition comparison"
  for (teaching, ingredients) in
      [(``AdjoinedRootNorm.multiplicationEntry,
          [``Algebra.leftMulMatrix_eq_repr_mul, ``AdjoinRoot.modByMonicHom_mk]),
       (``AdjoinedRootNorm.normCommutesWithMap,
          [``AdjoinedRootNorm.multiplicationEntry, ``Polynomial.map_modByMonic,
           ``Algebra.norm_eq_matrix_det, ``Matrix.det_reindex_self])] do
    unless (← getConstInfo teaching).isTheorem do
      throwError "{teaching} is not a theorem"
    let mut seen : NameSet := {}
    let mut pending : Array Name := #[teaching]
    while !pending.isEmpty do
      let name := pending.back!
      pending := pending.pop
      unless seen.contains name do
        seen := seen.insert name
        if env.getModuleIdxFor? name == some oldModule then
          throwError "Teaching proof delegates to the original norm module: {name}"
        if let some info := env.find? name then
          for dependency in info.getUsedConstantsAsSet do
            unless seen.contains dependency do
              pending := pending.push dependency
    for ingredient in ingredients do
      unless seen.contains ingredient do
        throwError "Missing the remainder or determinant step {ingredient}"
    let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
    let axioms ← collectAxioms teaching
    let extra := axioms.filter fun axiomName => !(allowed.contains axiomName)
    unless extra.isEmpty do
      throwError "Unexpected axioms in {teaching}: {extra}"
    logInfo m!"Checked {teaching}: unchanged type, isolated proof, axioms {axioms}"
