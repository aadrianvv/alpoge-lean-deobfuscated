import P.Roth.M.MultiplicitySixEffectiveNegativity
import SkolemPositivity.ClassFormDecomposition
import SkolemPositivity.ClassFormUniqueness
import SkolemPositivity.CoefficientIndependence
import SkolemPositivity.ComplexDominantRoot
import SkolemPositivity.CountSixNegativity
import SkolemPositivity.CriticalClassNormalForm
import SkolemPositivity.DominantRemainderEstimate
import SkolemPositivity.EffectiveAlgebraicData
import SkolemPositivity.RealDominantRoot

/-!
# Effective separation when the dominant count is six

Here “six” counts degrees plus one, not six distinct bases: the dominant
part has one real base and a conjugate pair, all with linear polynomials.
`criticalClassNormalForm` supplies the trigonometric expression and
its qualitative sign alternatives. The work here is quantitative.
For `M = algebraicClassDataBound k H + 1`, the bases and the coefficient
numerators and denominator are algebraic integers with all conjugates
bounded by `M`, in one field of degree at most `k!`.

Once the rotation differences `l^q - 1` and `l^m - z`, and the offset `g₀`,
are written as quotients of such integers, a lower bound for a nonzero
numerator gives a lower bound for the whole quotient. The differences
have bounds of scale `(3*M)^q` and `(3*M)^(m+1)` before applying the field
degree; the offset uses `(5*M)^2`. The bound for `l^m - z` excludes exact
hits. If the offset is zero, the source's alternative `7*A ≤ |B|` remains.

Source · project-03 · P.M51448, Alpöge–Anonymous–Claude. The two main
theorems retain their original types, with the same bound defined as
`algebraicClassDataBound` in the teaching proof. The private estimates
combine the preliminary lemmas for the needed common-bound cases. The
reversible draft is `Edition/P/Roth/C/CriticalClassParameterBounds.lean`.
-/

noncomputable section

namespace SkolemPositivityTeaching

open ArithmeticCore.Roth2.Positivity2 ArithmeticCore.Roth2.Subspace2 Polynomial

section NormEstimates

variable {K : Type} [Field K]

-- Project 03 · P.M51448 · lines 21–25 · adapted
private theorem boundedProduct {X Y : ℝ} {x y : K} (hx : IsIntegralWithHouseBound X x)
    (hy : IsIntegralWithHouseBound Y y) : IsIntegralWithHouseBound (X * Y) (x * y) :=
  ⟨hx.1.mul hy.1, fun σ => by
    rw [map_mul, norm_mul]
    exact mul_le_mul (hx.2 σ) (hy.2 σ) (norm_nonneg _) ((norm_nonneg _).trans (hx.2 σ))⟩

-- Project 03 · P.M51448 · lines 27–31 · adapted
private theorem boundedSum {X Y : ℝ} {x y : K} (hx : IsIntegralWithHouseBound X x)
    (hy : IsIntegralWithHouseBound Y y) : IsIntegralWithHouseBound (X + Y) (x + y) :=
  ⟨hx.1.add hy.1, fun σ => by
    rw [map_add]
    exact (norm_add_le _ _).trans (add_le_add (hx.2 σ) (hy.2 σ))⟩

-- Project 03 · P.M51448 · lines 33–37 · adapted
private theorem boundedDifference {X Y : ℝ} {x y : K} (hx : IsIntegralWithHouseBound X x)
    (hy : IsIntegralWithHouseBound Y y) : IsIntegralWithHouseBound (X + Y) (x - y) :=
  ⟨hx.1.sub hy.1, fun σ => by
    rw [map_sub]
    exact (norm_sub_le _ _).trans (add_le_add (hx.2 σ) (hy.2 σ))⟩

-- Project 03 · P.M51448 · lines 39–43 · adapted
private theorem boundedPower {X : ℝ} {x : K} (hx : IsIntegralWithHouseBound X x) (q : ℕ) :
    IsIntegralWithHouseBound (X ^ q) (x ^ q) :=
  ⟨hx.1.pow q, fun σ => by
    rw [map_pow, norm_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (hx.2 σ) q⟩

variable [NumberField K]

-- Project 03 · P.M51448 · lines 47–91 · adapted
/-- Use a common house bound for the numerator and denominator. Enlarging
the exponent to the degree bound weakens the lower bound. -/
private theorem nonzeroEmbeddingLower (σ : K →+* ℂ) {d : ℕ}
    (degreeLe : Module.finrank ℚ K ≤ d) {M : ℝ} (oneLe : 1 ≤ M)
    {x : K} (bounded : IsIntegralWithHouseBound M x) (nonzero : x ≠ 0) :
    (M ^ d)⁻¹ ≤ ‖σ x‖ := by
  have positive : 0 < M := zero_lt_one.trans_le oneLe
  exact (inv_anti₀ (pow_pos positive _) (pow_le_pow_right₀ oneLe degreeLe)).trans
    (embeddingNormFromHouseBound σ oneLe bounded nonzero)

private theorem quotientLower (σ : K →+* ℂ) {d : ℕ}
    (degreeLe : Module.finrank ℚ K ≤ d) {M : ℝ} (oneLe : 1 ≤ M)
    {x y : K} (boundedX : IsIntegralWithHouseBound M x) (nonzeroX : x ≠ 0)
    (boundedY : IsIntegralWithHouseBound M y) (nonzeroY : y ≠ 0) :
    (M ^ (d + 1))⁻¹ ≤ ‖σ x / σ y‖ := by
  have positive : 0 < M := zero_lt_one.trans_le oneLe
  have normDenominatorPos : 0 < ‖σ y‖ := norm_pos_iff.mpr ((map_ne_zero σ).mpr nonzeroY)
  have denominatorScaled : M⁻¹ * ‖σ y‖ ≤ 1 := by
    rw [inv_mul_le_iff₀ positive, mul_one]
    exact boundedY.2 σ
  rw [norm_div, le_div_iff₀ normDenominatorPos, pow_succ, mul_inv, mul_assoc]
  calc
    (M ^ d)⁻¹ * (M⁻¹ * ‖σ y‖) ≤ (M ^ d)⁻¹ * 1 :=
      mul_le_mul_of_nonneg_left denominatorScaled (inv_nonneg.mpr (pow_nonneg positive.le _))
    _ = (M ^ d)⁻¹ := mul_one _
    _ ≤ ‖σ x‖ := nonzeroEmbeddingLower σ degreeLe oneLe boundedX nonzeroX

private theorem quotientUpper (σ : K →+* ℂ) {d : ℕ}
    (degreeLe : Module.finrank ℚ K ≤ d) {M : ℝ} (oneLe : 1 ≤ M)
    {x y : K} (boundedX : IsIntegralWithHouseBound M x)
    (boundedY : IsIntegralWithHouseBound M y) (nonzeroY : y ≠ 0) :
    ‖σ x / σ y‖ ≤ M ^ (d + 1) := by
  have positive : 0 < M := zero_lt_one.trans_le oneLe
  have positivePower : 0 < M ^ d := pow_pos positive _
  have normDenominatorPos : 0 < ‖σ y‖ := norm_pos_iff.mpr ((map_ne_zero σ).mpr nonzeroY)
  rw [norm_div, div_le_iff₀ normDenominatorPos, pow_succ']
  calc
    ‖σ x‖ ≤ M := boundedX.2 σ
    _ = M * M ^ d * (M ^ d)⁻¹ := by rw [mul_assoc, mul_inv_cancel₀ positivePower.ne', mul_one]
    _ ≤ M * M ^ d * ‖σ y‖ := mul_le_mul_of_nonneg_left
      (nonzeroEmbeddingLower σ degreeLe oneLe boundedY nonzeroY)
      (mul_nonneg positive.le positivePower.le)

end NormEstimates

-- Project 03 · P.M51448 · lines 95–97 · adapted
private theorem reciprocalSlack {X : ℝ} (positive : 0 < X) (q : ℕ) :
    1 / (X + 1) ^ q ≤ (X ^ q)⁻¹ := by
  rw [one_div]
  exact inv_anti₀ (pow_pos positive q) (pow_le_pow_left₀ positive.le (by linarith) q)

-- Project 03 · P.M51448 · lines 99–119 · adapted
/-- Match each term of an arbitrary class form to the form with bounded
algebraic data. Taking polynomial coefficients exposes the common denominator. -/
theorem classFormAlgebraicCoordinates {k H : ℕ} {a : Fin k → ℤ} {u : ℕ → ℤ}
    (recurrence : BoundedRecurrenceData k H a u) {r : ℕ} (residue : r < skolemResiduePeriod k)
    {s : ℕ} {β : Fin s → ℂ} {Q : Fin s → ℂ[X]}
    (classForm : ResidueClassExponentialForm u (skolemResiduePeriod k) r β Q) :
    ∃ (K : Type) (_ : Field K) (_ : NumberField K) (σ : K →+* ℂ) (D : K),
      Module.finrank ℚ K ≤ k.factorial ∧ D ≠ 0 ∧
      IsIntegralWithHouseBound ((algebraicClassDataBound k H : ℝ) + 1) D ∧
      ∀ i, ∃ t : K, σ t = β i ∧ IsIntegralWithHouseBound ((algebraicClassDataBound k H : ℝ) + 1) t ∧
        ∀ n, ∃ y : K, IsIntegralWithHouseBound ((algebraicClassDataBound k H : ℝ) + 1) y ∧
          (Q i).coeff n = σ y / σ D := by
  obtain ⟨K, fieldK, numberFieldK, σ, -, degreeLe, -, allResidues⟩ :=
    algebraicClassDataBoundSpecification k H a u recurrence
  obtain ⟨_, bases, integralPolynomials, D, denominatorNe, boundedDenominator, boundedBases,
      boundedCoefficients, referenceForm⟩ := allResidues r residue
  have relaxBound : (algebraicClassDataBound k H : ℝ) ≤ (algebraicClassDataBound k H : ℝ) + 1 :=
    le_add_of_nonneg_right zero_le_one
  refine ⟨K, fieldK, numberFieldK, σ, D, degreeLe, denominatorNe,
    enlargeHouseBound relaxBound boundedDenominator, ?_⟩
  intro i
  obtain ⟨j, sameBase, samePolynomial⟩ :=
    existsMatchingClassTerm complexExponentialPolynomialsIndependent classForm referenceForm i
  refine ⟨bases j, sameBase, enlargeHouseBound relaxBound (boundedBases j), ?_⟩
  intro n
  refine ⟨(integralPolynomials j).coeff n, enlargeHouseBound relaxBound (boundedCoefficients j n), ?_⟩
  rw [← samePolynomial, coeff_C_mul, coeff_map, inv_mul_eq_div]

-- Project 03 · P.M51448 · lines 121–306 · adapted
theorem effectiveMultiplicitySixParameters :
    MultSixNormalFormBounds (fun k H => (algebraicClassDataBound k H + 1) ^ (k.factorial + 1))
      (fun k H => 2 * (algebraicClassDataBound k H + 1) ^ (k.factorial + 1))
      (fun k H => 2 * (algebraicClassDataBound k H + 1) ^ (k.factorial + 1))
      (fun k H => (5 * (algebraicClassDataBound k H + 1)) ^ (2 * (k.factorial + 1)))
      (fun k H => (3 * (algebraicClassDataBound k H + 1)) ^ (k.factorial + 1)) := by
  intro k H a u recurrence r residue s β Q classForm countSix notCritical notStable notOscillating
  -- Lines 127–136. First pass from an arbitrary class form to its dominant triple.
  have canonical :=
    classFormCanonicalOfUniqueness complexExponentialPolynomialsIndependent existsClassFormDecomposition
  obtain ⟨-, nondegenerate, paired⟩ := canonical k H a u recurrence r residue s β Q classForm
  have nonempty : 0 < s := (nonemptyWithPositiveRadiusOfCountSix classForm.2.1 countSix).1
  obtain ⟨i₀, realBase, realDegree⟩ :=
    realDominantRootExistsViaCesaro k H a u recurrence r residue s β Q classForm nonempty notOscillating
  obtain ⟨degreePos, j, dominant, otherBase, otherDegree⟩ :=
    complexDominantRootExistsFromCanonicity canonical k H a u recurrence r residue s β Q classForm
      nonempty notStable notOscillating
  obtain ⟨j', -, pairedPolynomial, realPolynomial, leadNe, slopeTwiceNorm, unitRotation,
      rotationNontorsion, normalForm⟩ :=
    criticalClassNormalForm classForm.1 nondegenerate paired realBase realDegree dominant otherBase
      otherDegree degreePos countSix notCritical notStable notOscillating
  obtain ⟨K, _, _, σ, D, degreeLe, denominatorNe, denominatorHouse, coordinates⟩ :=
    classFormAlgebraicCoordinates recurrence residue classForm
  set M : ℝ := (algebraicClassDataBound k H : ℝ) + 1 with M_def
  have oneLeM : 1 ≤ M := by
    rw [M_def]
    linarith [Nat.cast_nonneg (α := ℝ) (algebraicClassDataBound k H)]
  have Mpos : 0 < M := zero_lt_one.trans_le oneLeM

  -- Lines 137–181. p and t lift the bases ρ and βⱼ. At the real index,
  -- a₀ and a₁ are the constant and linear coefficient numerators.
  -- x₀, x₁ and y₀, y₁ play the same roles for the conjugate pair.
  obtain ⟨p, pImage, pHouse, realCoefficients⟩ := coordinates i₀
  obtain ⟨t, tImage, tHouse, complexCoefficients⟩ := coordinates j
  obtain ⟨_, _, _, conjugateCoefficients⟩ := coordinates j'
  obtain ⟨a₁, a₁House, a₁Image⟩ := realCoefficients 1
  obtain ⟨a₀, a₀House, a₀Image⟩ := realCoefficients 0
  obtain ⟨x₁, x₁House, x₁Image⟩ := complexCoefficients 1
  obtain ⟨x₀, x₀House, x₀Image⟩ := complexCoefficients 0
  obtain ⟨y₁, y₁House, y₁Image⟩ := conjugateCoefficients 1
  obtain ⟨y₀, y₀House, y₀Image⟩ := conjugateCoefficients 0
  have denominatorImageNe : σ D ≠ 0 := (map_ne_zero σ).mpr denominatorNe
  have pNe : p ≠ 0 := fun h => classForm.2.1 i₀ (by rw [← pImage, h, map_zero])
  have pImageNe : σ p ≠ 0 := (map_ne_zero σ).mpr pNe
  have conjugateLead : starRingEnd ℂ ((Q j).coeff 1) = σ y₁ / σ D := by
    rw [← y₁Image, pairedPolynomial, coeff_map]
  have conjugateConstant : starRingEnd ℂ ((Q j).coeff 0) = σ y₀ / σ D := by
    rw [← y₀Image, pairedPolynomial, coeff_map]
  have realCoefficientsImaginaryZero (n : ℕ) : ((Q i₀).coeff n).im = 0 := by
    have fixed := congrArg (fun P : ℂ[X] => P.coeff n) realPolynomial
    simp only [coeff_map] at fixed
    have equalToNegative := congrArg Complex.im fixed
    rw [Complex.conj_im] at equalToNegative
    linarith
  set A := ((Q i₀).coeff 1).re with A_def
  set z : ℂ := -2 * starRingEnd ℂ ((Q j).coeff 1) / (A : ℂ) with z_def
  set c : ℂ := (Q j).coeff 0 * z with c_def
  let l := β j / (dominantModulus2 β : ℂ)
  let g₀ := ((Q i₀).coeff 0).re + 2 * c.re
  obtain ⟨unitPhase, Apos, offsetAlternative, formula⟩ := normalForm A z c rfl rfl rfl
  have slopeImage : (A : ℂ) = σ a₁ / σ D := by
    rw [← a₁Image]
    exact Complex.ext (by simp [A_def]) (by simp [realCoefficientsImaginaryZero 1])
  have a₁Ne : a₁ ≠ 0 := by
    intro h
    rw [h, map_zero, zero_div] at slopeImage
    exact Apos.ne' (Complex.ofReal_eq_zero.mp slopeImage)
  have a₁ImageNe : σ a₁ ≠ 0 := (map_ne_zero σ).mpr a₁Ne
  have x₁Ne : x₁ ≠ 0 := fun h => leadNe (by rw [x₁Image, h, map_zero, zero_div])

  -- Lines 174–207. Bound the slope and the sine/cosine weights.
  have leadUpper : ‖(Q j).coeff 1‖ ≤ M ^ (k.factorial + 1) := by
    rw [x₁Image]
    exact quotientUpper σ degreeLe oneLeM x₁House denominatorHouse denominatorNe
  have leadLower : (M ^ (k.factorial + 1))⁻¹ ≤ ‖(Q j).coeff 1‖ := by
    rw [x₁Image]
    exact quotientLower σ degreeLe oneLeM x₁House x₁Ne denominatorHouse denominatorNe
  have slopeLower : 1 / (M ^ (k.factorial + 1) + 1) ≤ A :=
    calc
      _ ≤ (M ^ (k.factorial + 1))⁻¹ := by
        simpa only [pow_one] using reciprocalSlack (pow_pos Mpos (k.factorial + 1)) 1
      _ ≤ ‖(Q j).coeff 1‖ := leadLower
      _ ≤ A := by rw [A_def, slopeTwiceNorm]; linarith [norm_nonneg ((Q j).coeff 1)]
  have slopeUpper : A ≤ 2 * M ^ (k.factorial + 1) := by
    rw [A_def, slopeTwiceNorm]
    exact mul_le_mul_of_nonneg_left leadUpper two_pos.le
  have phaseAdjustedConstantBound : ‖c‖ ≤ M ^ (k.factorial + 1) := by
    rw [c_def, norm_mul, unitPhase, mul_one, x₀Image]
    exact quotientUpper σ degreeLe oneLeM x₀House denominatorHouse denominatorNe
  have sineWeightBound : |-2 * c.im| ≤ 2 * M ^ (k.factorial + 1) := by
    calc
      |-2 * c.im| = 2 * |c.im| := by rw [abs_mul]; norm_num
      _ ≤ 2 * ‖c‖ := mul_le_mul_of_nonneg_left (Complex.abs_im_le_norm c) two_pos.le
      _ ≤ _ := mul_le_mul_of_nonneg_left phaseAdjustedConstantBound two_pos.le
  have cosineWeightBound : |-2 * c.re| ≤ 2 * M ^ (k.factorial + 1) := by
    calc
      |-2 * c.re| = 2 * |c.re| := by rw [abs_mul]; norm_num
      _ ≤ 2 * ‖c‖ := mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm c) two_pos.le
      _ ≤ _ := mul_le_mul_of_nonneg_left phaseAdjustedConstantBound two_pos.le

  -- Lines 209–229. l^q - 1 = (t^q - p^q) / p^q after embedding.
  have awayFromOne (q : ℕ) (positiveQ : 0 < q) :
      1 / ((3 * M) ^ (k.factorial + 1) + 1) ^ q ≤ ‖l ^ q - 1‖ := by
    have difference : l ^ q - 1 = σ (t ^ q - p ^ q) / σ (p ^ q) := by
      unfold l
      rw [← realBase, ← pImage, ← tImage, map_sub, map_pow, map_pow, div_pow,
        div_sub_one (pow_ne_zero _ pImageNe)]
    have numeratorNe : t ^ q - p ^ q ≠ 0 := fun h => rotationNontorsion q positiveQ (by
      rw [← sub_eq_zero, difference, h, map_zero, zero_div])
    have powerAtLeastOne : 1 ≤ M ^ q := one_le_pow₀ oneLeM
    have threeLePower : (3 : ℝ) ≤ 3 ^ q := le_self_pow₀ (by norm_num) positiveQ.ne'
    have enlargedNumerator : M ^ q + M ^ q ≤ (3 * M) ^ q := by
      rw [mul_pow]
      nlinarith
    have enlargedDenominator : M ^ q ≤ (3 * M) ^ q :=
      pow_le_pow_left₀ Mpos.le (by linarith) q
    have estimate := quotientLower σ degreeLe (one_le_pow₀ (by linarith : 1 ≤ 3 * M))
      (enlargeHouseBound enlargedNumerator (boundedDifference (boundedPower tHouse q) (boundedPower pHouse q)))
      numeratorNe (enlargeHouseBound enlargedDenominator (boundedPower pHouse q)) (pow_ne_zero q pNe)
    have swapPowers :
        ((3 * M) ^ q) ^ (k.factorial + 1) = ((3 * M) ^ (k.factorial + 1)) ^ q := by
      rw [← pow_mul, ← pow_mul, mul_comm q]
    rw [← difference, swapPowers] at estimate
    exact (reciprocalSlack (pow_pos (mul_pos (by norm_num) Mpos) _) q).trans estimate

  -- Lines 231–261. Clearing the extra denominator from z costs one
  -- factor of M, so the scale in the bound changes from m to m + 1.
  have awayFromPhase (m : ℕ) (notHit : l ^ m ≠ z) :
      1 / ((3 * M) ^ (k.factorial + 1) + 1) ^ (m + 1) ≤ ‖l ^ m - z‖ := by
    have difference :
        l ^ m - z = σ (t ^ m * a₁ + (y₁ + y₁) * p ^ m) / σ (p ^ m * a₁) := by
      unfold l
      rw [z_def, conjugateLead, slopeImage, ← realBase, ← pImage, ← tImage]
      simp only [map_add, map_mul, map_pow, div_pow]
      field_simp
      ring
    have numeratorNe : t ^ m * a₁ + (y₁ + y₁) * p ^ m ≠ 0 := fun h => notHit (by
      rw [← sub_eq_zero, difference, h, map_zero, zero_div])
    have powerAtLeastOne : 1 ≤ M ^ m := one_le_pow₀ oneLeM
    have threeLePower : (3 : ℝ) ≤ 3 ^ (m + 1) :=
      le_self_pow₀ (by norm_num) (Nat.succ_ne_zero m)
    have enlargedNumerator : M ^ m * M + (M + M) * M ^ m ≤ (3 * M) ^ (m + 1) := by
      rw [mul_pow, pow_succ M m]
      nlinarith [mul_le_mul_of_nonneg_right threeLePower (mul_pos (pow_pos Mpos m) Mpos).le]
    have enlargedDenominator : M ^ m * M ≤ (3 * M) ^ (m + 1) := by
      rw [← pow_succ]
      exact pow_le_pow_left₀ Mpos.le (by linarith) _
    have numeratorHouse :=
      boundedSum (boundedProduct (boundedPower tHouse m) a₁House)
        (boundedProduct (boundedSum y₁House y₁House) (boundedPower pHouse m))
    have estimate := quotientLower σ degreeLe (one_le_pow₀ (by linarith : 1 ≤ 3 * M))
      (enlargeHouseBound enlargedNumerator numeratorHouse) numeratorNe
      (enlargeHouseBound enlargedDenominator (boundedProduct (boundedPower pHouse m) a₁House))
      (mul_ne_zero (pow_ne_zero m pNe) a₁Ne)
    have swapPowers :
        ((3 * M) ^ (m + 1)) ^ (k.factorial + 1) = ((3 * M) ^ (k.factorial + 1)) ^ (m + 1) := by
      rw [← pow_mul, ← pow_mul, mul_comm (m + 1)]
    rw [← difference, swapPowers] at estimate
    exact (reciprocalSlack (pow_pos (mul_pos (by norm_num) Mpos) _) (m + 1)).trans estimate

  -- Lines 263–306. Use c + conj(c) to express the real offset as a field
  -- quotient. If it is negative, its absolute value equals -g₀.
  have offsetGap :
      1 / ((5 * M) ^ (2 * (k.factorial + 1)) + 1) ≤ -g₀ ∨ (g₀ = 0 ∧ 7 * A ≤ |-2 * c.im|) := by
    change g₀ < 0 ∨ (g₀ = 0 ∧ 7 * A ≤ |-2 * c.im|) at offsetAlternative
    rcases offsetAlternative with negative | zeroCase
    · left
      let S := a₀ * a₁ - ((x₀ * y₁ + x₀ * y₁) + (y₀ * x₁ + y₀ * x₁))
      have realConstantCast : ((((Q i₀).coeff 0).re : ℝ) : ℂ) = (Q i₀).coeff 0 :=
        Complex.ext (by simp) (by simp [realCoefficientsImaginaryZero 0])
      have conjugatePhase : starRingEnd ℂ z = -2 * (Q j).coeff 1 / A := by
        rw [z_def]
        simp only [map_div₀, map_mul, map_neg, map_ofNat, Complex.conj_conj, Complex.conj_ofReal]
      have offsetImage : (g₀ : ℂ) = σ S / σ (D * a₁) := by
        calc
          _ = (Q i₀).coeff 0 + (c + starRingEnd ℂ c) := by
            unfold g₀
            rw [Complex.add_conj]
            push_cast
            rw [realConstantCast]
          _ = (Q i₀).coeff 0 +
                ((Q j).coeff 0 * z + starRingEnd ℂ ((Q j).coeff 0) * starRingEnd ℂ z) := by
            rw [c_def, map_mul]
          _ = _ := by
            unfold S
            rw [conjugatePhase, z_def, conjugateLead, conjugateConstant, a₀Image, x₀Image, x₁Image, slopeImage]
            simp only [map_sub, map_add, map_mul]
            field_simp
            ring
      have numeratorNe : S ≠ 0 := by
        intro h
        rw [h, map_zero, zero_div] at offsetImage
        exact negative.ne (Complex.ofReal_eq_zero.mp offsetImage)
      have crossTermOne := boundedProduct x₀House y₁House
      have crossTermTwo := boundedProduct y₀House x₁House
      have numeratorHouse := boundedDifference (boundedProduct a₀House a₁House)
        (boundedSum (boundedSum crossTermOne crossTermOne) (boundedSum crossTermTwo crossTermTwo))
      have enlargedNumerator : M * M + ((M * M + M * M) + (M * M + M * M)) ≤ (5 * M) ^ 2 := by
        nlinarith
      have enlargedDenominator : M * M ≤ (5 * M) ^ 2 := by nlinarith
      have estimate := quotientLower σ degreeLe (one_le_pow₀ (by linarith : 1 ≤ 5 * M))
        (enlargeHouseBound enlargedNumerator numeratorHouse) numeratorNe
        (enlargeHouseBound enlargedDenominator (boundedProduct denominatorHouse a₁House))
        (mul_ne_zero denominatorNe a₁Ne)
      rw [← offsetImage, Complex.norm_real, Real.norm_eq_abs, abs_of_neg negative, ← pow_mul] at estimate
      calc
        _ ≤ ((5 * M) ^ (2 * (k.factorial + 1)))⁻¹ := by
          simpa only [pow_one] using
            reciprocalSlack (pow_pos (mul_pos (by norm_num) Mpos) (2 * (k.factorial + 1))) 1
        _ ≤ -g₀ := estimate
    · exact Or.inr zeroCase

  -- Lines 182–183 (witnesses). The estimates above use real arithmetic;
  -- the specification takes natural-valued bound functions.
  refine ⟨l, z, A, -2 * c.im, -2 * c.re, g₀, unitRotation, unitPhase, ?_, ?_, ?_, ?_, ?_, ?_, ?_, formula⟩
  all_goals
    push_cast
    rw [← M_def]
    assumption

-- Project 03 · P.M51448 · lines 308–334 · adapted
/-- The parameter bounds are built from the input bound and factorial by
computable arithmetic. No search for the normal-form witnesses is required here. -/
theorem computableMultiplicitySixParameters : HasComputableMultSixBounds := by
  let M (k H : ℕ) := algebraicClassDataBound k H + 1
  let d (k : ℕ) := k.factorial + 1
  have computableAdd {f g : ℕ × ℕ → ℕ} (hf : Computable f) (hg : Computable g) :
      Computable fun p => f p + g p := Primrec.nat_add.to_comp.comp hf hg
  have computableMul {f g : ℕ × ℕ → ℕ} (hf : Computable f) (hg : Computable g) :
      Computable fun p => f p * g p := Primrec.nat_mul.to_comp.comp hf hg
  have computablePow {f g : ℕ × ℕ → ℕ} (hf : Computable f) (hg : Computable g) :
      Computable fun p => f p ^ g p := naturalPowerPrimitiveRecursive.to_comp.comp hf hg
  have Mcomputable : Computable fun p : ℕ × ℕ => M p.1 p.2 :=
    computableAdd computableAlgebraicClassDataBound (.const 1)
  have dComputable : Computable fun p : ℕ × ℕ => d p.1 :=
    computableAdd (factorialPrimitiveRecursive.to_comp.comp Computable.fst) (.const 1)
  have slopeLowerComputable : Computable fun p : ℕ × ℕ => M p.1 p.2 ^ d p.1 :=
    computablePow Mcomputable dComputable
  have upperComputable : Computable fun p : ℕ × ℕ => 2 * M p.1 p.2 ^ d p.1 :=
    computableMul (.const 2) slopeLowerComputable
  have offsetComputable : Computable fun p : ℕ × ℕ => (5 * M p.1 p.2) ^ (2 * d p.1) :=
    computablePow (computableMul (.const 5) Mcomputable) (computableMul (.const 2) dComputable)
  have rotationComputable : Computable fun p : ℕ × ℕ => (3 * M p.1 p.2) ^ d p.1 :=
    computablePow (computableMul (.const 3) Mcomputable) dComputable
  exact ⟨fun k H => M k H ^ d k, fun k H => 2 * M k H ^ d k, fun k H => 2 * M k H ^ d k,
    fun k H => (5 * M k H) ^ (2 * d k), fun k H => (3 * M k H) ^ d k, slopeLowerComputable,
    upperComputable, upperComputable, offsetComputable, rotationComputable, effectiveMultiplicitySixParameters⟩

end SkolemPositivityTeaching
