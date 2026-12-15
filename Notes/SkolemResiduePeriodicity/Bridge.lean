import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.FieldTheory.PolynomialGaloisGroup
import Mathlib.NumberTheory.NumberField.Basic

/-!
The argument uses two descriptions of the same sequence. In the splitting
field the last estimates apply to a quotient index. Over the integers the
question is whether the unscaled term is zero.
-/

namespace SkolemResiduePeriodicity
open Polynomial

-- Project 03 · P.M50225 · lines 9–18 · adapted: read off the top coefficient.
theorem characteristicPolynomialMonicAndDegree (order : ℕ) (coefficients : Fin order → ℤ) :
    let polynomial : ℤ[X] := X ^ order - ∑ i : Fin order, C (coefficients i) * X ^ (Fin.rev i : ℕ)
    polynomial.Monic ∧ polynomial.natDegree = order := by
  let correction : ℤ[X] := ∑ i : Fin order, C (coefficients i) * X ^ (Fin.rev i : ℕ)
  let polynomial := X ^ order - correction
  change polynomial.Monic ∧ polynomial.natDegree = order
  have lowerTerms (j : ℕ) (hj : order ≤ j) : correction.coeff j = 0 := by
    simp only [correction, finsetSum_coeff, coeff_C_mul_X_pow]
    refine Finset.sum_eq_zero fun i _ => ?_
    split
    · rename_i h
      exact False.elim ((Fin.rev i).isLt.not_ge (h ▸ hj))
    · rfl
  have topCoefficient : polynomial.coeff order = 1 := by
    simp [polynomial, coeff_sub, lowerTerms order le_rfl]
  have noHigherCoefficient : polynomial.natDegree ≤ order := by
    refine natDegree_le_iff_coeff_eq_zero.2 fun j hj => ?_
    simp [polynomial, coeff_sub, coeff_X_pow, (ne_of_gt hj), lowerTerms j hj.le]
  exact ⟨monic_of_natDegree_le_of_coeff_eq_one order noHigherCoefficient topCoefficient,
    natDegree_eq_of_le_of_coeff_ne_zero noHigherCoefficient (by simp [topCoefficient])⟩

-- Project 03 · P.M50225 · lines 37–46 · adapted: isolate the general Galois bound.
theorem splittingFieldDegreeAtMostFactorial (f : ℚ[X]) :
    Module.finrank ℚ f.SplittingField ≤ f.natDegree.factorial := by
  have : Fact ((f.map (algebraMap ℚ f.SplittingField)).Splits) := ⟨SplittingField.splits f⟩
  have : IsGalois ℚ f.SplittingField := { }
  have faithfulAction :
      Nat.card f.Gal ≤ Nat.card (Equiv.Perm (f.rootSet f.SplittingField)) :=
    Nat.card_le_card_of_injective _ (Gal.galActionHom_injective f f.SplittingField)
  have boundOnPermutations :
      Nat.card (Equiv.Perm (f.rootSet f.SplittingField)) ≤ f.natDegree.factorial := by
    rw [Nat.card_perm, Nat.card_coe_set_eq]
    exact Nat.factorial_le (ncard_rootSet_le f f.SplittingField)
  exact (IsGalois.card_aut_eq_finrank ℚ f.SplittingField).symm.le.trans
    (faithfulAction.trans boundOnPermutations)

-- Project 03 · P.M50225 · lines 47–58 · adapted: generation for any set containing the roots.
theorem generatesOfContainsSplittingRoots (f : ℚ[X]) (generators : Set f.SplittingField)
    (contains : f.rootSet f.SplittingField ⊆ generators) :
    IntermediateField.adjoin ℚ generators = ⊤ := by
  have generates :
      (⊤ : Subalgebra ℚ f.SplittingField) ≤ (IntermediateField.adjoin ℚ generators).toSubalgebra := by
    calc
      ⊤ = Algebra.adjoin ℚ (f.rootSet f.SplittingField) := (SplittingField.adjoin_rootSet f).symm
      _ ≤ Algebra.adjoin ℚ generators := Algebra.adjoin_mono contains
      _ ≤ (IntermediateField.adjoin ℚ generators).toSubalgebra :=
        IntermediateField.algebra_adjoin_le_adjoin ℚ generators
  exact eq_top_iff.2 fun _ hx => generates hx

-- Project 03 · P.M50225 · lines 59–71 · adapted: separate zero reflection from division.
theorem integerZerosRepeatFromResidueCollapse {K : Type*} [Field K] [CharZero K]
    (sequence : ℕ → ℤ) (scaledValue : ℕ → K) (scale : K) (scaleNonzero : scale ≠ 0)
    (period cutoff : ℕ) (periodPositive : 0 < period)
    (representation : ∀ t, scale * (sequence t : K) = scaledValue t)
    (collapse : ∀ r q, r < period → cutoff < q → scaledValue (period * q + r) = 0 →
      ∀ q', scaledValue (period * q' + r) = 0) :
    ∀ a b, period * (cutoff + 1) < a → period * (cutoff + 1) < b →
      a % period = b % period → (sequence a = 0 ↔ sequence b = 0) := by
  have reflectsZero (t : ℕ) : scaledValue t = 0 ↔ sequence t = 0 := by
    rw [← representation, mul_eq_zero, or_iff_right scaleNonzero, Int.cast_eq_zero]
  have transport (a b : ℕ) (late : period * (cutoff + 1) < a)
      (sameResidue : a % period = b % period) (isZero : sequence a = 0) : sequence b = 0 := by
    have quotientLate : cutoff < a / period :=
      (Nat.le_div_iff_mul_le periodPositive).2 (by simpa [Nat.mul_comm] using late.le)
    have firstZero : scaledValue (period * (a / period) + a % period) = 0 := by
      simpa only [Nat.div_add_mod] using (reflectsZero a).2 isZero
    have secondZero := collapse (a % period) (a / period) (Nat.mod_lt _ periodPositive)
      quotientLate firstZero (b / period)
    exact (reflectsZero b).1 (by simpa only [sameResidue, Nat.div_add_mod] using secondZero)
  intro a b lateA lateB sameResidue
  exact ⟨transport a b lateA sameResidue, transport b a lateB sameResidue.symm⟩

end SkolemResiduePeriodicity
