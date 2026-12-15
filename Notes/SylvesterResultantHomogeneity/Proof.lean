module

public import P.Arithmetic.H.HomogeneousIdealEliminationStatements

@[expose] public section

/-!
Project 05, P.M49760:16–82 (adapted). In each nonzero determinant term, a
permutation uses every row weight and every column weight once. The
Sylvester shifts identify the degree of each coefficient as the difference
of the corresponding weights.
-/

namespace SylvesterResultantHomogeneityTeaching

open MvPolynomial
open ArithmeticCore.WeightedCopyFamily.HasJacobianPowerIdentity

variable {K : Type} [Field K]

-- Project 05 · P.M49760 · lines 34–38 · adapted
/-- Subtracting permuted row weights leaves the same degree for every matching. -/
private theorem permutationDegree {n : ℕ} (rowWeight colWeight : Fin n → ℕ)
    (permutation : Equiv.Perm (Fin n)) (fits : ∀ c, rowWeight (permutation c) ≤ colWeight c)
    (degree : ℕ) (balance : degree + ∑ r, rowWeight r = ∑ c, colWeight c) :
    (∑ c, (colWeight c - rowWeight (permutation c))) = degree := by
  exact Nat.add_right_cancel (by
    calc
      (∑ c, (colWeight c - rowWeight (permutation c))) + ∑ r, rowWeight r =
          (∑ c, (colWeight c - rowWeight (permutation c))) + ∑ c, rowWeight (permutation c) := by
        rw [Equiv.sum_comp permutation rowWeight]
      _ = ∑ c, colWeight c := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun c _ => Nat.sub_add_cancel (fits c)
      _ = degree + ∑ r, rowWeight r := balance.symm)

-- Project 05 · P.M49760 · lines 16–38 · w418678 · adapted
theorem determinantHomogeneousFromWeightBalance {σ : Type} {n : ℕ}
    (M : Matrix (Fin n) (Fin n) (MvPolynomial σ K))
    (rowWeight colWeight : Fin n → ℕ)
    (entryDegree : ∀ r c, M r c ≠ 0 →
      rowWeight r ≤ colWeight c ∧ (M r c).IsHomogeneous (colWeight c - rowWeight r))
    (degree : ℕ) (balance : degree + ∑ r, rowWeight r = ∑ c, colWeight c) :
    M.det.IsHomogeneous degree := by
  classical
  rw [Matrix.det_apply']
  refine IsHomogeneous.sum _ _ _ fun permutation _ => ?_
  have unsignedTerm : (∏ c, M (permutation c) c).IsHomogeneous degree := by
    by_cases zeroEntry : ∃ c, M (permutation c) c = 0
    · obtain ⟨c, entryZero⟩ := zeroEntry
      rw [Finset.prod_eq_zero (f := fun i => M (permutation i) i) (Finset.mem_univ c) entryZero]
      exact isHomogeneous_zero _ _ _
    · have nonzero (c : Fin n) : M (permutation c) c ≠ 0 := fun h => zeroEntry ⟨c, h⟩
      have total := permutationDegree rowWeight colWeight permutation
        (fun c => (entryDegree (permutation c) c (nonzero c)).1) degree balance
      rw [← total]
      exact IsHomogeneous.prod Finset.univ (fun c => M (permutation c) c)
        (fun c => colWeight c - rowWeight (permutation c))
        (fun c _ => (entryDegree (permutation c) c (nonzero c)).2)
  have constantSign : IsHomogeneous ((Equiv.Perm.sign permutation : ℤ) : MvPolynomial σ K) 0 := by
    rw [← map_intCast (C : K →+* MvPolynomial σ K)]
    exact isHomogeneous_C _ _
  simpa only [zero_add] using constantSign.mul unsignedTerm

-- Project 05 · P.M49760 · lines 40–42 · w837131
theorem homogeneousCoefficientAfterEliminating {q m k : ℕ} {f : MvPolynomial (Fin (q + 1)) K}
    (homogeneous : f.IsHomogeneous m) (indexFits : k ≤ m) :
    ((finSuccEquiv K q f).coeff k).IsHomogeneous (m - k) :=
  homogeneous.finSuccEquiv_coeff_isHomogeneous k (m - k) (by omega)

-- Project 05 · P.M49760 · lines 44–45 · w240890
/-- Either block shifts its coefficient column by the same offset. -/
def sylvesterColumnWeight (m : ℕ) (c : Fin (m + m)) : ℕ :=
  Fin.addCases (fun j : Fin m => m + (j : ℕ)) (fun j : Fin m => m + (j : ℕ)) c

-- Project 05 · P.M49760 · lines 47–50 · w657410 · adapted
theorem sylvesterWeightBalance (m : ℕ) :
    m * m + ∑ r : Fin (m + m), (r : ℕ) = ∑ c, sylvesterColumnWeight m c := by
  -- Paired column weights are both m + j, while paired row weights are j and m + j.
  have oneBlock : (∑ j : Fin m, (m + (j : ℕ))) = m * m + ∑ j : Fin m, (j : ℕ) := by
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  simp only [Fin.sum_univ_add, sylvesterColumnWeight, Fin.addCases_left, Fin.addCases_right,
    Fin.val_castAdd, Fin.val_natAdd, oneBlock]
  ac_rfl

-- Project 05 · P.M49760 · lines 58–75 · adapted
private noncomputable def shiftedCoefficient {q : ℕ} (p : Polynomial (MvPolynomial (Fin q) K)) (m row offset : ℕ) :
    MvPolynomial (Fin q) K :=
  if row ∈ Set.Icc offset (offset + m) then p.coeff (row - offset) else 0

/-- A nonzero slot lies within the coefficient column, where its index is row minus offset. -/
private theorem shiftedCoefficientDegree {q m : ℕ} {f : MvPolynomial (Fin (q + 1)) K}
    (homogeneous : f.IsHomogeneous m) (row offset : ℕ)
    (nonzero : shiftedCoefficient (finSuccEquiv K q f) m row offset ≠ 0) :
    row ≤ m + offset ∧
      (shiftedCoefficient (finSuccEquiv K q f) m row offset).IsHomogeneous (m + offset - row) := by
  by_cases inColumn : row ∈ Set.Icc offset (offset + m)
  · have lower : offset ≤ row := inColumn.1
    have upper : row ≤ offset + m := inColumn.2
    have indexFits : row - offset ≤ m := by omega
    have sameDegree : m - (row - offset) = m + offset - row := by omega
    refine ⟨by omega, ?_⟩
    simpa only [shiftedCoefficient, ite_eq_left inColumn, ← sameDegree] using
      homogeneousCoefficientAfterEliminating homogeneous indexFits
  · have slotZero : shiftedCoefficient (finSuccEquiv K q f) m row offset = 0 := by
      simp only [shiftedCoefficient, ite_eq_right inColumn]
    exact (nonzero slotZero).elim

-- Project 05 · P.M49760 · lines 52–75 · w608427 · adapted
theorem sylvesterEntryDegree {q m : ℕ} {f g : MvPolynomial (Fin (q + 1)) K}
    (homogeneousF : f.IsHomogeneous m) (homogeneousG : g.IsHomogeneous m) (r c : Fin (m + m))
    (nonzero : (finSuccEquiv K q f).sylvester (finSuccEquiv K q g) m m r c ≠ 0) :
    (r : ℕ) ≤ sylvesterColumnWeight m c ∧
      ((finSuccEquiv K q f).sylvester (finSuccEquiv K q g) m m r c).IsHomogeneous
        (sylvesterColumnWeight m c - r) := by
  induction c using Fin.addCases with
  | left offset =>
    have nonzeroSlot : shiftedCoefficient (finSuccEquiv K q g) m r offset ≠ 0 := by
      simpa only [Polynomial.sylvester, Matrix.of_apply, Fin.addCases_left, shiftedCoefficient]
        using nonzero
    simpa only [Polynomial.sylvester, Matrix.of_apply, Fin.addCases_left, sylvesterColumnWeight,
      shiftedCoefficient] using shiftedCoefficientDegree homogeneousG r offset nonzeroSlot
  | right offset =>
    have nonzeroSlot : shiftedCoefficient (finSuccEquiv K q f) m r offset ≠ 0 := by
      simpa only [Polynomial.sylvester, Matrix.of_apply, Fin.addCases_right, shiftedCoefficient]
        using nonzero
    simpa only [Polynomial.sylvester, Matrix.of_apply, Fin.addCases_right, sylvesterColumnWeight,
      shiftedCoefficient] using shiftedCoefficientDegree homogeneousF r offset nonzeroSlot

-- Project 05 · P.M49760 · lines 80–82 · w118145 · adapted
theorem resultantHomogeneousOfEqualDegree : ResultantHomogeneity := by
  intro K _ q m f g homogeneousF homogeneousG
  change ((finSuccEquiv K q f).sylvester (finSuccEquiv K q g) m m).det.IsHomogeneous (m * m)
  exact determinantHomogeneousFromWeightBalance _ Fin.val (sylvesterColumnWeight m)
    (sylvesterEntryDegree homogeneousF homogeneousG) (m * m) (sylvesterWeightBalance m)

end SylvesterResultantHomogeneityTeaching
