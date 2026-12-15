import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.Norm.Defs

/-!
For a monic polynomial `G`, the quotient by `G` has the power basis
`1, root G, …, root G ^ (G.natDegree - 1)`. The norm of the class of
`H` is the determinant of multiplication by that class. Computing one
column is polynomial division by `G`, which is compatible with every
coefficient homomorphism when the divisor is monic.
-/

set_option autoImplicit false

open Polynomial

namespace AdjoinedRootNorm

-- Project 02 · P.M33800 · lines 6–15 · adapted

/-- Column `j` is the vector of coefficients of the remainder of `H * X^j`. -/
theorem multiplicationEntry {R : Type*} [CommRing R] {G : R[X]} (monicG : G.Monic)
    (H : R[X]) (i j : Fin (AdjoinRoot.powerBasis' monicG).dim) :
    Algebra.leftMulMatrix (AdjoinRoot.powerBasis' monicG).basis (AdjoinRoot.mk G H) i j =
      ((H * X ^ (j : ℕ)) %ₘ G).coeff i := by
  have basisVector : (AdjoinRoot.powerBasis' monicG).basis j =
      AdjoinRoot.mk G (X ^ (j : ℕ)) := by
    rw [PowerBasis.coe_basis, AdjoinRoot.powerBasis'_gen, ← AdjoinRoot.mk_X, map_pow]
  rw [Algebra.leftMulMatrix_eq_repr_mul, basisVector, ← map_mul]
  change (AdjoinRoot.powerBasisAux' monicG).repr _ i = _
  exact (AdjoinRoot.powerBasisAux'_repr_apply_to_fun monicG _ i).trans
    (congrArg (fun remainder => remainder.coeff (i : ℕ)) (AdjoinRoot.modByMonicHom_mk monicG _))

-- Project 02 · P.M33800 · lines 17–32 · adapted

/-- A monic adjoined-root norm commutes with any coefficient homomorphism. -/
theorem normCommutesWithMap {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    {G : R[X]} (monicG : G.Monic) (H : R[X]) :
    f (Algebra.norm R (AdjoinRoot.mk G H)) =
      Algebra.norm S (AdjoinRoot.mk (G.map f) (H.map f)) := by
  -- In a trivial target ring the two norm values are automatically equal.
  nontriviality S
  have monicImage := monicG.map f
  let source := Algebra.leftMulMatrix (AdjoinRoot.powerBasis' monicG).basis (AdjoinRoot.mk G H)
  let target := Algebra.leftMulMatrix (AdjoinRoot.powerBasis' monicImage).basis
    (AdjoinRoot.mk (G.map f) (H.map f))
  let sameIndices : Fin (AdjoinRoot.powerBasis' monicG).dim ≃
      Fin (AdjoinRoot.powerBasis' monicImage).dim :=
    finCongr (monicG.natDegree_map f).symm
  have entriesSpecialize : Matrix.reindex sameIndices sameIndices (f.mapMatrix source) =
      target := by
    ext i j
    have row : ((sameIndices.symm i : Fin (AdjoinRoot.powerBasis' monicG).dim) : ℕ) = i := rfl
    have column : ((sameIndices.symm j : Fin (AdjoinRoot.powerBasis' monicG).dim) : ℕ) = j := rfl
    change f (source (sameIndices.symm i) (sameIndices.symm j)) = target i j
    dsimp only [source, target]
    rw [multiplicationEntry, multiplicationEntry, ← Polynomial.coeff_map,
      Polynomial.map_modByMonic f monicG, Polynomial.map_mul, Polynomial.map_pow,
      Polynomial.map_X, row, column]
  calc
    _ = f source.det := congrArg f
      (Algebra.norm_eq_matrix_det (AdjoinRoot.powerBasis' monicG).basis _)
    _ = (f.mapMatrix source).det := f.map_det source
    _ = (Matrix.reindex sameIndices sameIndices (f.mapMatrix source)).det :=
      (Matrix.det_reindex_self sameIndices _).symm
    _ = target.det := congrArg Matrix.det entriesSpecialize
    _ = _ := (Algebra.norm_eq_matrix_det (AdjoinRoot.powerBasis' monicImage).basis _).symm

end AdjoinedRootNorm
