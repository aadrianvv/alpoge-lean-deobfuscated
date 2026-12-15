import Mathlib.Algebra.Polynomial.OfFn
import Mathlib.FieldTheory.Minpoly.IsIntegrallyClosed
import Mathlib.NumberTheory.NumberField.InfinitePlace.Embeddings
import Mathlib.Tactic.NormNum
import Lean.Elab.Tactic.Omega

/-!
# Count a finite pool of bounded algebraic integers

Source: [project-03 P.M09757:53–121](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-03/src/P/M09757.lean#L53-L121).
A degree bound and a bound on each integer coefficient give a finite
list of polynomials. Each contributes at most its degree many roots.
An integral element whose conjugates have norm at most 3 occurs in
this pool, since the elementary-symmetric coefficient estimate bounds
the coefficients of its minimal polynomial by 6 to the field degree.
-/

noncomputable section

namespace NontorsionHeightGapTeaching

open NumberField Module Polynomial

/-- Coefficient vectors of length d + 1 in the integer interval
[-C,C] give all the polynomials under consideration. -/
def boundedIntegerPolynomials (d C : ℕ) : Finset ℤ[X] :=
  (Fintype.piFinset fun _ : Fin (d + 1) => Finset.Icc (-(C : ℤ)) C).image
    (Polynomial.ofFn (d + 1))

theorem cardBoundedIntegerPolynomialsLe (d C : ℕ) :
    (boundedIntegerPolynomials d C).card ≤ (2 * C + 1) ^ (d + 1) := by
  unfold boundedIntegerPolynomials
  refine Finset.card_image_le.trans (le_of_eq ?_)
  rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin, Int.card_Icc]
  congr 1
  omega

theorem natDegreeLeOfMemBoundedIntegerPolynomials {d C : ℕ} {p : ℤ[X]}
    (member : p ∈ boundedIntegerPolynomials d C) : p.natDegree ≤ d := by
  obtain ⟨coefficients, -, rfl⟩ := Finset.mem_image.mp member
  exact Nat.lt_succ_iff.mp (Polynomial.ofFn_natDegree_lt (Nat.succ_pos d) coefficients)

theorem memBoundedIntegerPolynomials {d C : ℕ} (p : ℤ[X]) (degreeLe : p.natDegree ≤ d)
    (coefficientBound : ∀ i, |p.coeff i| ≤ C) : p ∈ boundedIntegerPolynomials d C := by
  apply Finset.mem_image.mpr
  refine ⟨fun i => p.coeff i, ?_, ?_⟩
  · simp only [Fintype.mem_piFinset, Finset.mem_Icc]
    exact fun i => abs_le.mp (coefficientBound i)
  · rw [Polynomial.ofFn_eq_sum_monomial, Fin.sum_univ_eq_sum_range
      (fun i => monomial i (p.coeff i)) (d + 1)]
    exact (p.as_sum_range' (d + 1) (Nat.lt_succ_of_le degreeLe)).symm

open scoped Classical in
def boundedPolynomialRoots (K : Type) [Field K] (d C : ℕ) : Finset K :=
  (boundedIntegerPolynomials d C).biUnion fun p => (p.map (algebraMap ℤ K)).roots.toFinset

/-- Count the polynomials first, then at most d roots per polynomial. -/
theorem cardBoundedPolynomialRootsLe {K : Type} [Field K] (d C : ℕ) :
    (boundedPolynomialRoots K d C).card ≤ (2 * C + 1) ^ (d + 1) * d := by
  classical
  have rootsPerPolynomial (p : ℤ[X]) (member : p ∈ boundedIntegerPolynomials d C) :
      ((p.map (algebraMap ℤ K)).roots.toFinset).card ≤ d :=
    (Multiset.toFinset_card_le _).trans ((card_roots' _).trans
      (natDegree_map_le.trans (natDegreeLeOfMemBoundedIntegerPolynomials member)))
  unfold boundedPolynomialRoots
  refine Finset.card_biUnion_le.trans ((Finset.sum_le_card_nsmul _ _ d rootsPerPolynomial).trans ?_)
  rw [smul_eq_mul]
  exact Nat.mul_le_mul_right d (cardBoundedIntegerPolynomialsLe d C)

variable {K : Type} [Field K] [NumberField K]

/-- A minimal polynomial witnesses membership in the root pool.
The binomial coefficient bound supplies 2^d and the conjugate bound 3^d. -/
theorem memBoundedRootsOfIntegralSmallConjugates {x : K} (integral : IsIntegral ℤ x)
    (smallConjugates : ∀ embedding : K →+* ℂ, ‖embedding x‖ ≤ 3) :
    x ∈ boundedPolynomialRoots K (Module.finrank ℚ K) (6 ^ Module.finrank ℚ K) := by
  classical
  have rationalMinpoly := minpoly.isIntegrallyClosed_eq_field_fractions' ℚ integral
  have degreeLe : (minpoly ℤ x).natDegree ≤ Module.finrank ℚ K := by
    rw [← (minpoly.monic integral).natDegree_map (algebraMap ℤ ℚ), ← rationalMinpoly]
    exact minpoly.natDegree_le x
  have coefficientBound (i : ℕ) :
      |(minpoly ℤ x).coeff i| ≤ ((6 ^ Module.finrank ℚ K : ℕ) : ℤ) := by
    have embeddingCoefficientBound := Embeddings.coeff_bdd_of_norm_le (A := ℂ) smallConjugates i
    rw [rationalMinpoly, coeff_map, eq_intCast, Int.norm_cast_rat, Int.norm_eq_abs,
      show max (3 : ℝ) 1 = 3 by norm_num] at embeddingCoefficientBound
    have binomialBound :
        (((Module.finrank ℚ K).choose (Module.finrank ℚ K / 2) : ℕ) : ℝ) ≤
          2 ^ Module.finrank ℚ K := by
      exact_mod_cast Nat.choose_le_two_pow _ _
    have castBound : |((minpoly ℤ x).coeff i : ℝ)| ≤ ((6 ^ Module.finrank ℚ K : ℕ) : ℝ) := calc
      _ ≤ 3 ^ Module.finrank ℚ K * ((Module.finrank ℚ K).choose (Module.finrank ℚ K / 2) : ℝ) :=
        embeddingCoefficientBound
      _ ≤ 3 ^ Module.finrank ℚ K * 2 ^ Module.finrank ℚ K :=
        mul_le_mul_of_nonneg_left binomialBound (pow_nonneg (by norm_num) _)
      _ = _ := by push_cast; rw [← mul_pow]; norm_num
    rw [← Int.cast_abs] at castBound
    exact_mod_cast castBound
  refine Finset.mem_biUnion.mpr ⟨minpoly ℤ x,
    memBoundedIntegerPolynomials _ degreeLe coefficientBound, ?_⟩
  rw [Multiset.mem_toFinset]
  refine (mem_roots ((minpoly.monic integral).map (algebraMap ℤ K)).ne_zero).mpr ?_
  rw [IsRoot.def, eval_map, ← aeval_def]
  exact minpoly.aeval ℤ x

end NontorsionHeightGapTeaching
