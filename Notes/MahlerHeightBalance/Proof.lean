module

public import Notes.MahlerDiscriminant.IntegerLogBound
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
public import Mathlib.NumberTheory.Height.NumberField
public import Mathlib.NumberTheory.NumberField.Discriminant.Defs
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
Project 05, P.M92478, lines 33–49 and 165–202. The logarithmic Mahler
bound feeds the final absorption inequality: the auxiliary sample length
makes the root height's coefficient exceed the feedback coefficient by one.
This is the last branch of the old argument, not the full conditional bound.
-/

@[expose] public section

namespace MahlerHeightBalanceTeaching

open NumberField Module Polynomial IntermediateField

/-- The arithmetic comparison in P.M92478, lines 33–49 (`w513871`). -/
theorem absorbMahlerHeightFeedback {r n d h L e a C : ℝ}
    (fieldDegreeAtLeastOne : 1 ≤ d) (fieldDegreeLePolynomial : d ≤ n)
    (polynomialDegreeLeCutoff : n ≤ r) (heightNonneg : 0 ≤ h) (logMeasureNonneg : 0 ≤ L)
    (logMeasureFromHeight : L ≤ (r + 1) * r ^ 2 * h)
    (enoughSamples : 3 * r * ((r + 1) * r ^ 2) + 1 ≤ e)
    (heightBalance : e * h ≤ a + L +
      (n * (n - 1) * Real.log 2 + (2 * n - 2) * L) +
      (d - 1) * (Real.log 2 + L) + C) :
    L ≤ (r + 1) * r ^ 2 * (a + r ^ 2 * Real.log 2 + C) := by
  let heightFactor := (r + 1) * r ^ 2
  have oneLePolynomialDegree := fieldDegreeAtLeastOne.trans fieldDegreeLePolynomial
  have oneLeCutoff := oneLePolynomialDegree.trans polynomialDegreeLeCutoff
  have cutoffNonneg : 0 ≤ r := zero_le_one.trans oneLeCutoff
  have factorNonneg : 0 ≤ heightFactor := by dsimp [heightFactor]; positivity
  change L ≤ heightFactor * h at logMeasureFromHeight
  change 3 * r * heightFactor + 1 ≤ e at enoughSamples
  have degreeCost : n * (n - 1) + (d - 1) ≤ r ^ 2 := by
    have productLe : n * (n - 1) ≤ r * (r - 1) :=
      mul_le_mul polynomialDegreeLeCutoff (sub_le_sub_right polynomialDegreeLeCutoff 1)
        (sub_nonneg.mpr oneLePolynomialDegree) cutoffNonneg
    linarith only [productLe, fieldDegreeLePolynomial.trans polynomialDegreeLeCutoff]
  have constantCost :
      (n * (n - 1) + (d - 1)) * Real.log 2 ≤ r ^ 2 * Real.log 2 :=
    mul_le_mul_of_nonneg_right degreeCost (Real.log_nonneg one_le_two)
  have measureCost : (2 * n - 2 + d) * L ≤ 3 * r * L :=
    mul_le_mul_of_nonneg_right (by linarith only [fieldDegreeLePolynomial, polynomialDegreeLeCutoff])
      logMeasureNonneg
  have heightCost : 3 * r * L ≤ (3 * r * heightFactor) * h := by
    have hmul := mul_le_mul_of_nonneg_left logMeasureFromHeight
      (mul_nonneg (by norm_num : (0 : ℝ) ≤ 3) cutoffNonneg)
    simpa only [mul_assoc] using hmul
  have residualLe : (e - 3 * r * heightFactor) * h ≤ a + r ^ 2 * Real.log 2 + C := by
    linarith only [heightBalance, constantCost, measureCost, heightCost]
  have residualGe : h ≤ (e - 3 * r * heightFactor) * h := by
    calc
      h = 1 * h := (one_mul _).symm
      _ ≤ (e - 3 * r * heightFactor) * h :=
        mul_le_mul_of_nonneg_right (by linarith only [enoughSamples]) heightNonneg
  exact logMeasureFromHeight.trans
    (mul_le_mul_of_nonneg_left (residualGe.trans residualLe) factorNonneg)

/-- The nonempty-root branch of P.M92478, lines 165–202, after the root has
been selected and all input bounds proved. The three numerical estimates and
the upper bound on the explicit power of 3 are inputs, not new conclusions. -/
theorem finishMahlerHeightBalance
    (r : ℕ) (f : ℤ[X]) (c : ℤ) (β : ℂ) [NumberField ℚ⟮β⟯] (G G' : ℕ → ℕ)
    (polynomialNonzero : f ≠ 0) (polynomialDegreeLeCutoff : f.natDegree ≤ r)
    (fieldDegreeLePolynomial : finrank ℚ ℚ⟮β⟯ ≤ f.natDegree)
    (multiplierNonzero : c ≠ 0) (polynomialDiscrNonzero : f.discr ≠ 0)
    (multiplierDividesFactorial : c ∣ (r.factorial : ℤ)) :
    let J := 6 * (r * ((r + 1) * r ^ 2)) + 6
    let N := (r + 1) * r ^ 2 * (r.factorial + r ^ 2 + G (J + r))
    let p := f.map (Int.castRingHom ℂ)
    let x := AdjoinSimple.gen ℚ β
    Real.log |(NumberField.discr ℚ⟮β⟯ : ℝ)| ≤
        finrank ℚ ℚ⟮β⟯ * ((finrank ℚ ℚ⟮β⟯ : ℝ) - 1) * Real.log (2 * p.mahlerMeasure) →
    ((J : ℝ) / 2 - 2) * (Height.logHeight₁ x / finrank ℚ ℚ⟮β⟯) ≤
        Real.log |((c * f.leadingCoeff * f.discr : ℤ) : ℝ)| +
          Real.log |(NumberField.discr ℚ⟮β⟯ : ℝ)| / finrank ℚ ℚ⟮β⟯ + G (J + r) →
    Real.log p.mahlerMeasure ≤
        ((r : ℝ) + 1) * (r : ℝ) ^ 2 * (Height.logHeight₁ x / finrank ℚ ℚ⟮β⟯) →
    (3 : ℕ) ^ N ≤ G' r →
    p.mahlerMeasure ≤ G' r := by
  intro J N p x fieldDiscrBound rootBalance logMeasureFromHeight growthBound
  have hp : p = f.map (Int.castRingHom ℂ) := rfl
  have coeffNe : f.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr polynomialNonzero
  have pNe : p ≠ 0 := (Polynomial.map_ne_zero_iff (Int.castRingHom ℂ).injective_int).mpr polynomialNonzero
  have measurePos := mahlerMeasure_pos_of_ne_zero pNe
  have leadingCoeffCast : p.leadingCoeff = (f.leadingCoeff : ℂ) :=
    leadingCoeff_map_of_injective (Int.castRingHom ℂ).injective_int f
  have leadingNorm : ‖p.leadingCoeff‖ = |(f.leadingCoeff : ℝ)| := by
    rw [leadingCoeffCast, ← Complex.ofReal_intCast, Complex.norm_real, Real.norm_eq_abs]
  have leadingAbsLe : |(f.leadingCoeff : ℝ)| ≤ p.mahlerMeasure :=
    leadingNorm ▸ leadingCoeff_le_mahlerMeasure p
  have absLeadingGe : 1 ≤ |(f.leadingCoeff : ℝ)| := by
    exact_mod_cast Int.one_le_abs coeffNe
  have measureGe := absLeadingGe.trans leadingAbsLe

  have fieldDegreeGe : 1 ≤ finrank ℚ ℚ⟮β⟯ := finrank_pos
  have fieldDegreePos : (0 : ℝ) < finrank ℚ ℚ⟮β⟯ := by exact_mod_cast fieldDegreeGe
  have normalizedFieldDiscr :
      Real.log |(NumberField.discr ℚ⟮β⟯ : ℝ)| / finrank ℚ ℚ⟮β⟯ ≤
        ((finrank ℚ ℚ⟮β⟯ : ℝ) - 1) * (Real.log 2 + Real.log p.mahlerMeasure) := by
    apply (div_le_iff₀ fieldDegreePos).2
    rw [Real.log_mul two_ne_zero measurePos.ne'] at fieldDiscrBound
    simpa only [mul_assoc, mul_comm, mul_left_comm] using fieldDiscrBound
  have polynomialDiscrBound := MahlerDiscriminantTeaching.integerLogDiscriminantLeMahler f (fieldDegreeGe.trans fieldDegreeLePolynomial)
  rw [← hp] at polynomialDiscrBound

  have multiplierAbsLe : |(c : ℝ)| ≤ r.factorial := by
    exact_mod_cast Int.le_of_dvd (by exact_mod_cast r.factorial_pos) ((abs_dvd c _).2 multiplierDividesFactorial)
  have logMultiplierLe : Real.log |(c : ℝ)| ≤ Real.log r.factorial :=
    Real.log_le_log (by positivity) multiplierAbsLe
  have logLeadingLe : Real.log |(f.leadingCoeff : ℝ)| ≤ Real.log p.mahlerMeasure :=
    Real.log_le_log (by positivity) leadingAbsLe
  have logProduct :
      Real.log |((c * f.leadingCoeff * f.discr : ℤ) : ℝ)| =
        Real.log |(c : ℝ)| + Real.log |(f.leadingCoeff : ℝ)| + Real.log |(f.discr : ℝ)| := by
    have absCastNe (z : ℤ) (hz : z ≠ 0) : |(z : ℝ)| ≠ 0 :=
      abs_ne_zero.mpr (Int.cast_ne_zero.mpr hz)
    have multiplierAbsNe := absCastNe c multiplierNonzero
    have leadingAbsNe := absCastNe f.leadingCoeff coeffNe
    have discrAbsNe := absCastNe f.discr polynomialDiscrNonzero
    calc
      _ = Real.log (|(c : ℝ)| * |(f.leadingCoeff : ℝ)| * |(f.discr : ℝ)|) := by
        simp only [Int.cast_mul, abs_mul]
      _ = _ :=
        (Real.log_mul (mul_ne_zero multiplierAbsNe leadingAbsNe) discrAbsNe).trans
          (congrArg (· + Real.log |(f.discr : ℝ)|) (Real.log_mul multiplierAbsNe leadingAbsNe))

  let rootHeight : ℝ := Height.logHeight₁ x / finrank ℚ ℚ⟮β⟯
  have rootHeightNonneg : 0 ≤ rootHeight :=
    div_nonneg (Height.zero_le_logHeight₁ x) fieldDegreePos.le
  let L : ℝ := Real.log p.mahlerMeasure
  have logMeasureNonneg : 0 ≤ L := Real.log_nonneg measureGe
  have enoughSamples :
      3 * (r : ℝ) * (((r : ℝ) + 1) * (r : ℝ) ^ 2) + 1 ≤ (J : ℝ) / 2 - 2 := by
    dsimp [J]
    push_cast
    apply le_of_eq
    ring
  have combinedBalance :
      ((J : ℝ) / 2 - 2) * rootHeight ≤ Real.log r.factorial + L +
        ((f.natDegree : ℝ) * ((f.natDegree : ℝ) - 1) * Real.log 2 +
          (2 * (f.natDegree : ℝ) - 2) * L) +
        ((finrank ℚ ℚ⟮β⟯ : ℝ) - 1) * (Real.log 2 + L) + G (J + r) := by
    dsimp only [rootHeight, L]
    rw [logProduct] at rootBalance
    linarith only [rootBalance, logMultiplierLe, logLeadingLe, polynomialDiscrBound, normalizedFieldDiscr]
  have absorbed := absorbMahlerHeightFeedback
    (r := (r : ℝ)) (n := f.natDegree) (d := finrank ℚ ℚ⟮β⟯)
    (by exact_mod_cast fieldDegreeGe) (by exact_mod_cast fieldDegreeLePolynomial) (by exact_mod_cast polynomialDegreeLeCutoff)
    rootHeightNonneg logMeasureNonneg logMeasureFromHeight enoughSamples combinedBalance

  have factorialCost : Real.log r.factorial ≤ (r.factorial : ℝ) :=
    Real.log_le_self (by positivity)
  have logTwoCost : (r : ℝ) ^ 2 * Real.log 2 ≤ (r : ℝ) ^ 2 := by
    have logTwoLeOne : Real.log 2 ≤ 1 := by linarith only [Real.log_two_lt_d9]
    simpa only [mul_one] using mul_le_mul_of_nonneg_left logTwoLeOne (sq_nonneg (r : ℝ))
  have logMeasureLeBudget : L ≤ N := by
    dsimp only [N]
    push_cast
    exact absorbed.trans (mul_le_mul_of_nonneg_left
      (add_le_add (add_le_add factorialCost logTwoCost) (le_refl _)) (by positivity))
  have expOneLeThree : Real.exp 1 ≤ 3 := Real.exp_one_lt_d9.le.trans (by norm_num)
  calc
    p.mahlerMeasure = Real.exp L := (Real.exp_log measurePos).symm
    _ ≤ Real.exp N := Real.exp_le_exp.mpr logMeasureLeBudget
    _ = Real.exp 1 ^ N := by rw [← Real.exp_one_pow]
    _ ≤ (3 : ℝ) ^ N := pow_le_pow_left₀ (Real.exp_pos 1).le expOneLeThree N
    _ ≤ G' r := by exact_mod_cast growthBound

end MahlerHeightBalanceTeaching
