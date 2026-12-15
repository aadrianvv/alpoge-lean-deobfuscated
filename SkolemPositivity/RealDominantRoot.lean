import P.Roth.C.ClassificationProofPlanStatements

/-!
# A nonoscillating class has a positive real root of maximal degree

Let `ρ` be the largest base modulus and `d` the largest polynomial degree
among bases of modulus `ρ`. Divide the exponential polynomial by
`ρ^m m^d`. Up to an error tending to zero, the result is a sum of powers
of unit complex numbers, weighted by the degree-`d` coefficients.

Nonoscillation makes the real part of this leading sum nonnegative.
Real-valuedness of the original sequence makes its imaginary part tend to
zero. The Cesàro mean of a unit power `z^m` vanishes unless `z = 1`.
If the leading sum had no nonzero constant-frequency coefficient, its mean
and then its mean norm would tend to zero. But rotating by the inverse of
any one frequency isolates that coefficient in the mean, without changing
the norm. All coefficients would vanish, contradicting maximal degree.
Thus `z = 1` occurs with nonzero weight, so its original base is `+ρ`.

Source · project-03 · P.M12567 (Alpöge, Anonymous and Claude). This adaptation
retains all six theorem types and separates frequency isolation from the
asymptotic reduction. The reversible reading is
`Edition/P/Roth/R/RealDominantRootViaCesaro.lean`.
-/

namespace SkolemPositivityTeaching

open ArithmeticCore.Roth2.Positivity2 ArithmeticCore.Roth2.Subspace2
  Polynomial Filter Topology Finset

-- Project 03 · P.M12567 · lines 9–29 · adapted
theorem cesaroMeanOfUnitPowers {z : ℂ} (unitNorm : ‖z‖ = 1) :
    Tendsto (fun M : ℕ => (M : ℝ)⁻¹ • ∑ m ∈ range M, z ^ m) atTop
      (𝓝 (if z = 1 then 1 else 0)) := by
  by_cases constantFrequency : z = 1
  · subst z
    rw [if_pos rfl]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ne_atTop 0] with M nonzero
    simp only [one_pow, sum_const, card_range, nsmul_eq_mul, mul_one, Complex.real_smul]
    push_cast
    rw [inv_mul_cancel₀ (Nat.cast_ne_zero.mpr nonzero : (M : ℂ) ≠ 0)]
  · rw [if_neg constantFrequency]
    have geometricSumBound (M : ℕ) : ‖∑ m ∈ range M, z ^ m‖ ≤ 2 / ‖z - 1‖ := by
      rw [geom_sum_eq constantFrequency, norm_div]
      apply div_le_div_of_nonneg_right _ (norm_nonneg _)
      calc
        ‖z ^ M - 1‖ ≤ ‖z ^ M‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
        _ = 2 := by rw [norm_pow, unitNorm]; norm_num
    refine squeeze_zero_norm (a := fun M : ℕ => (M : ℝ)⁻¹ * (2 / ‖z - 1‖)) ?_ ?_
    · intro M
      rw [norm_smul, Real.norm_eq_abs, abs_inv, Nat.abs_cast]
      exact mul_le_mul_of_nonneg_left (geometricSumBound M) (by positivity)
    · simpa using (tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ)).mul_const (2 / ‖z - 1‖)

-- Project 03 · P.M12567 · lines 31–45 · adapted
theorem cesaroMeanOfFiniteUnitSum {ι : Type*} (indices : Finset ι) (amplitude frequency : ι → ℂ)
    (unitFrequency : ∀ i ∈ indices, ‖frequency i‖ = 1) :
    Tendsto (fun M : ℕ => (M : ℝ)⁻¹ • ∑ m ∈ range M,
      ∑ i ∈ indices, amplitude i * frequency i ^ m) atTop
      (𝓝 (∑ i ∈ indices, if frequency i = 1 then amplitude i else 0)) := by
  have distributeMean (M : ℕ) :
      (M : ℝ)⁻¹ • ∑ m ∈ range M, ∑ i ∈ indices, amplitude i * frequency i ^ m =
        ∑ i ∈ indices, amplitude i * ((M : ℝ)⁻¹ • ∑ m ∈ range M, frequency i ^ m) := by
    rw [Finset.sum_comm, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.mul_sum, mul_smul_comm]
  simp_rw [distributeMean]
  refine tendsto_finsetSum _ fun i member => ?_
  have meanLimit := (cesaroMeanOfUnitPowers (unitFrequency i member)).const_mul (amplitude i)
  convert meanLimit using 2
  split_ifs <;> simp

-- Project 03 · P.M12567 · lines 47–69 · adapted
theorem scaledPolynomialTendsToCoefficient {P : ℂ[X]} {d : ℕ} (degreeBound : P.natDegree ≤ d) :
    Tendsto (fun m : ℕ => P.eval (m : ℂ) / (m : ℂ) ^ d) atTop (𝓝 (P.coeff d)) := by
  have scaledMonomialsLimit : Tendsto
      (fun m : ℕ => ∑ j ∈ range (d + 1), P.coeff j * ((m : ℂ)⁻¹) ^ (d - j))
      atTop (𝓝 (∑ j ∈ range (d + 1), P.coeff j * (0 : ℂ) ^ (d - j))) :=
    tendsto_finsetSum _ fun j _ => (tendsto_inv_atTop_nhds_zero_nat.pow _).const_mul _
  have limitIsTopCoefficient :
      ∑ j ∈ range (d + 1), P.coeff j * (0 : ℂ) ^ (d - j) = P.coeff d := by
    rw [Finset.sum_eq_single d]
    · simp
    · intro j inRange distinct
      have degreeLe : j ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp inRange)
      have powerNonzero : d - j ≠ 0 := by omega
      simp [zero_pow powerNonzero]
    · exact fun notInRange => (notInRange (Finset.mem_range.mpr (Nat.lt_succ_self d))).elim
  rw [limitIsTopCoefficient] at scaledMonomialsLimit
  refine scaledMonomialsLimit.congr' ?_
  filter_upwards [eventually_ne_atTop 0] with m mNonzero
  have castNonzero : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr mNonzero
  rw [eval_eq_sum_range' (Nat.lt_succ_of_le degreeBound), Finset.sum_div]
  refine Finset.sum_congr rfl fun j inRange => ?_
  have degreeLe : j ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp inRange)
  have splitPower : (m : ℂ) ^ d = (m : ℂ) ^ j * (m : ℂ) ^ (d - j) := by
    rw [← pow_add, Nat.add_sub_cancel' degreeLe]
  rw [inv_pow, mul_div_assoc, splitPower, div_mul_eq_div_div,
    div_self (pow_ne_zero _ castNonzero), one_div]

-- Project 03 · P.M12567 · lines 71–91 · adapted
theorem scaledPolynomialTimesSubunitPowerTendsToZero {P : ℂ[X]} {z : ℂ} (subunit : ‖z‖ < 1)
    (d : ℕ) :
    Tendsto (fun m : ℕ => P.eval (m : ℂ) * z ^ m / (m : ℂ) ^ d) atTop (𝓝 0) := by
  have smallWithoutDivision : Tendsto (fun m : ℕ => P.eval (m : ℂ) * z ^ m) atTop (𝓝 0) := by
    have expandPolynomial (m : ℕ) : P.eval (m : ℂ) * z ^ m =
        ∑ j ∈ range (P.natDegree + 1), P.coeff j * ((m : ℂ) ^ j * z ^ m) := by
      rw [eval_eq_sum_range, Finset.sum_mul]
      exact Finset.sum_congr rfl fun j _ => by ring
    simp_rw [expandPolynomial]
    rw [show (0 : ℂ) = ∑ j ∈ range (P.natDegree + 1), P.coeff j * 0 by simp]
    refine tendsto_finsetSum _ fun j _ => Tendsto.const_mul _ ?_
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have geometricBeatsMonomial := tendsto_pow_const_mul_const_pow_of_abs_lt_one j
      (r := ‖z‖) (by rwa [abs_of_nonneg (norm_nonneg z)])
    simpa [norm_mul, norm_pow, Complex.norm_natCast] using geometricBeatsMonomial
  refine squeeze_zero_norm' ?_ (tendsto_zero_iff_norm_tendsto_zero.mp smallWithoutDivision)
  filter_upwards [eventually_ge_atTop 1] with m mAtLeastOne
  rw [norm_div]
  apply div_le_self (norm_nonneg _)
  rw [norm_pow, Complex.norm_natCast]
  exact one_le_pow₀ (by exact_mod_cast mAtLeastOne)

-- Project 03 · P.M12567 · lines 182–249 · adapted (extracted frequency argument)
private theorem nonzeroConstantFrequency {ι : Type*} (indices : Finset ι)
    (amplitude frequency : ι → ℂ)
    (distinctFrequencies : Function.Injective frequency)
    (unitFrequency : ∀ i ∈ indices, ‖frequency i‖ = 1)
    (realPartNonnegative : ∀ m : ℕ, 0 ≤ (∑ i ∈ indices, amplitude i * frequency i ^ m).re)
    (imaginaryPartVanishes : Tendsto
      (fun m : ℕ => (∑ i ∈ indices, amplitude i * frequency i ^ m).im) atTop (𝓝 0))
    (nonzeroAmplitude : ∃ i ∈ indices, amplitude i ≠ 0) :
    ∃ i ∈ indices, frequency i = 1 ∧ amplitude i ≠ 0 := by
  classical
  let wave (m : ℕ) := ∑ i ∈ indices, amplitude i * frequency i ^ m
  by_contra noConstantFrequency
  have constantCoefficientsSumZero :
      (∑ i ∈ indices, if frequency i = 1 then amplitude i else 0) = 0 := by
    refine Finset.sum_eq_zero fun i member => ?_
    split_ifs with constant
    · by_contra nonzero
      exact noConstantFrequency ⟨i, member, constant, nonzero⟩
    · rfl
  have complexMeanZero :
      Tendsto (fun M : ℕ => (M : ℝ)⁻¹ • ∑ m ∈ range M, wave m) atTop (𝓝 0) := by
    simpa only [constantCoefficientsSumZero, wave] using
      cesaroMeanOfFiniteUnitSum indices amplitude frequency unitFrequency
  have realMeanZero :
      Tendsto (fun M : ℕ => (M : ℝ)⁻¹ * ∑ m ∈ range M, (wave m).re) atTop (𝓝 0) := by
    have projectedMean := (Complex.continuous_re.tendsto 0).comp complexMeanZero
    rw [Complex.zero_re] at projectedMean
    refine projectedMean.congr fun M => ?_
    rw [Function.comp_apply, Complex.real_smul, Complex.re_ofReal_mul, Complex.re_sum]
  have absoluteImaginaryMeanZero :
      Tendsto (fun M : ℕ => (M : ℝ)⁻¹ * ∑ m ∈ range M, |(wave m).im|) atTop (𝓝 0) := by
    simpa only [abs_zero, wave] using imaginaryPartVanishes.abs.cesaro
  have normMeanZero :
      Tendsto (fun M : ℕ => (M : ℝ)⁻¹ * ∑ m ∈ range M, ‖wave m‖) atTop (𝓝 0) := by
    refine squeeze_zero
      (g := fun M : ℕ => (M : ℝ)⁻¹ * ∑ m ∈ range M, (wave m).re +
        (M : ℝ)⁻¹ * ∑ m ∈ range M, |(wave m).im|)
      (fun M => mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => norm_nonneg _))
      (fun M => ?_) (by simpa only [add_zero] using realMeanZero.add absoluteImaginaryMeanZero)
    rw [← mul_add, ← Finset.sum_add_distrib]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun m _ => ?_) (by positivity)
    calc
      ‖wave m‖ ≤ |(wave m).re| + |(wave m).im| := Complex.norm_le_abs_re_add_abs_im _
      _ = (wave m).re + |(wave m).im| := by rw [abs_of_nonneg (realPartNonnegative m)]

  obtain ⟨j, inIndices, amplitudeNonzero⟩ := nonzeroAmplitude
  have frequencyNonzero : frequency j ≠ 0 := by
    intro isZero
    have normOne := unitFrequency j inIndices
    rw [isZero, norm_zero] at normOne
    exact zero_ne_one normOne
  let rotated (m : ℕ) := ∑ i ∈ indices, amplitude i * (frequency i * (frequency j)⁻¹) ^ m
  have rotatedFrequencyUnit (i : ι) (member : i ∈ indices) :
      ‖frequency i * (frequency j)⁻¹‖ = 1 := by
    rw [norm_mul, norm_inv, unitFrequency i member, unitFrequency j inIndices, inv_one, mul_one]
  have isolatedCoefficient :
      (∑ i ∈ indices, if frequency i * (frequency j)⁻¹ = 1 then amplitude i else 0) = amplitude j := by
    rw [Finset.sum_eq_single j]
    · simp [mul_inv_cancel₀ frequencyNonzero]
    · intro i _ different
      have notConstant : frequency i * (frequency j)⁻¹ ≠ 1 :=
        fun constant => different (distinctFrequencies ((mul_inv_eq_one₀ frequencyNonzero).mp constant))
      rw [if_neg notConstant]
    · exact fun missing => (missing inIndices).elim
  have rotatedMeanIsCoefficient :
      Tendsto (fun M : ℕ => (M : ℝ)⁻¹ • ∑ m ∈ range M, rotated m) atTop (𝓝 (amplitude j)) := by
    simpa only [rotated, isolatedCoefficient] using
      cesaroMeanOfFiniteUnitSum indices amplitude (fun i => frequency i * (frequency j)⁻¹)
        rotatedFrequencyUnit

  -- Multiplying by the inverse j-th phase does not change any norm.
  have rotatedHasSameNorm (m : ℕ) : ‖rotated m‖ = ‖wave m‖ := by
    have factorRotation : rotated m = wave m * ((frequency j)⁻¹) ^ m := by
      dsimp only [rotated, wave]
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [mul_pow]
      ring
    rw [factorRotation, norm_mul, norm_pow, norm_inv, unitFrequency j inIndices, inv_one, one_pow, mul_one]
  have rotatedMeanZero :
      Tendsto (fun M : ℕ => (M : ℝ)⁻¹ • ∑ m ∈ range M, rotated m) atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun M => ?_) normMeanZero
    rw [norm_smul, Real.norm_eq_abs, abs_inv, Nat.abs_cast]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    calc
      ‖∑ m ∈ range M, rotated m‖ ≤ ∑ m ∈ range M, ‖rotated m‖ := norm_sum_le _ _
      _ = ∑ m ∈ range M, ‖wave m‖ := Finset.sum_congr rfl fun m _ => rotatedHasSameNorm m
  exact amplitudeNonzero (tendsto_nhds_unique rotatedMeanIsCoefficient rotatedMeanZero)

-- Project 03 · P.M12567 · lines 93–254 · adapted
theorem realDominantRootOfNonoscillatingRealSum {size : ℕ} {bases : Fin size → ℂ}
    {polynomials : Fin size → ℂ[X]} (distinctBases : Function.Injective bases)
    (basesNonzero : ∀ i, bases i ≠ 0) (polynomialsNonzero : ∀ i, polynomials i ≠ 0)
    (sumIsReal : ∀ m : ℕ, (exponentialPolynomialValue bases polynomials m).im = 0)
    (nonempty : 0 < size) (notOscillating : ¬IsOscillatingClass2 bases polynomials) :
    ∃ i, bases i = (dominantModulus2 bases : ℂ) ∧ (polynomials i).natDegree =
      maximalDominantDegree bases polynomials := by
  classical
  let ρ := dominantModulus2 bases
  let d := maximalDominantDegree bases polynomials
  let circle := maximalModulusIndices bases
  change ∃ i, bases i = (ρ : ℂ) ∧ (polynomials i).natDegree = d

  -- Both the maximum modulus and the maximum degree on that circle are attained.
  have normLeRadius (i : Fin size) : ‖bases i‖ ≤ ρ := by
    change ‖bases i‖ ≤ ((Finset.univ.sup fun j => ‖bases j‖₊ : NNReal) : ℝ)
    calc
      ‖bases i‖ = ((‖bases i‖₊ : NNReal) : ℝ) := (coe_nnnorm _).symm
      _ ≤ _ := NNReal.coe_le_coe.mpr (Finset.le_sup (f := fun j => ‖bases j‖₊) (Finset.mem_univ i))
  have allIndicesNonempty : (Finset.univ : Finset (Fin size)).Nonempty :=
    ⟨⟨0, nonempty⟩, Finset.mem_univ _⟩
  obtain ⟨radiusIndex, _, maxNorm⟩ :=
    Finset.exists_mem_eq_sup Finset.univ allIndicesNonempty fun i => ‖bases i‖₊
  have normEqRadius : ‖bases radiusIndex‖ = ρ := by
    change ‖bases radiusIndex‖ = ((Finset.univ.sup fun i => ‖bases i‖₊ : NNReal) : ℝ)
    rw [maxNorm, coe_nnnorm]
  have radiusPositive : 0 < ρ :=
    normEqRadius ▸ norm_pos_iff.mpr (basesNonzero radiusIndex)
  have radiusNonzero : (ρ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr radiusPositive.ne'
  have memCircle (i : Fin size) : i ∈ circle ↔ ‖bases i‖ = ρ := by
    change i ∈ Finset.univ.filter (fun j => ‖bases j‖ = ρ) ↔ ‖bases i‖ = ρ
    rw [Finset.mem_filter]
    exact and_iff_right (Finset.mem_univ i)
  obtain ⟨maxDegreeIndex, onCircle, attainsDegree⟩ := Finset.exists_mem_eq_sup circle
    ⟨radiusIndex, (memCircle radiusIndex).mpr normEqRadius⟩ fun i => (polynomials i).natDegree
  have maxDegree : (polynomials maxDegreeIndex).natDegree = d := attainsDegree.symm
  have degreeLeMax (i : Fin size) (member : i ∈ circle) : (polynomials i).natDegree ≤ d :=
    Finset.le_sup (f := fun i => (polynomials i).natDegree) member

  let frequency (i : Fin size) := bases i / (ρ : ℂ)
  let amplitude (i : Fin size) := (polynomials i).coeff d
  let leading (m : ℕ) := ∑ i ∈ circle, amplitude i * frequency i ^ m
  have frequencyNorm (i : Fin size) : ‖frequency i‖ = ‖bases i‖ / ρ := by
    dsimp only [frequency]
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg radiusPositive.le]
  have unitFrequency (i : Fin size) (member : i ∈ circle) : ‖frequency i‖ = 1 := by
    rw [frequencyNorm, (memCircle i).mp member, div_self radiusPositive.ne']
  have subunitFrequency (i : Fin size) (outside : i ∉ circle) : ‖frequency i‖ < 1 := by
    rw [frequencyNorm, div_lt_one radiusPositive]
    exact lt_of_le_of_ne (normLeRadius i) fun equal => outside ((memCircle i).mpr equal)
  have factorRadius (i : Fin size) (m : ℕ) : bases i ^ m = (ρ : ℂ) ^ m * frequency i ^ m := by
    rw [← mul_pow]
    dsimp only [frequency]
    congr 1
    field_simp

  have leadingRealNonnegative (m : ℕ) : 0 ≤ (leading m).re := by
    have unscaledNonnegative : 0 ≤ dominantLead2 bases polynomials m :=
      not_lt.mp fun negative => notOscillating ⟨m, negative⟩
    have factorLeading : (∑ i ∈ circle, amplitude i * bases i ^ m) = ((ρ ^ m : ℝ) : ℂ) * leading m := by
      dsimp only [leading]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [factorRadius]
      push_cast
      ring
    change 0 ≤ (∑ i ∈ circle, amplitude i * bases i ^ m).re at unscaledNonnegative
    rw [factorLeading, Complex.re_ofReal_mul] at unscaledNonnegative
    exact (mul_nonneg_iff_of_pos_left (pow_pos radiusPositive m)).mp unscaledNonnegative

  -- The full normalized sum is still real; the normalizing factor is real.
  let scaledFull (m : ℕ) :=
    ∑ i, (polynomials i).eval (m : ℂ) * frequency i ^ m / (m : ℂ) ^ d
  have scaledFullReal (m : ℕ) : (scaledFull m).im = 0 := by
    have normalizeFull : scaledFull m =
        exponentialPolynomialValue bases polynomials m / (((m : ℝ) ^ d * ρ ^ m : ℝ) : ℂ) := by
      dsimp only [scaledFull, exponentialPolynomialValue]
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [factorRadius, show (polynomials i).eval (m : ℂ) * ((ρ : ℂ) ^ m * frequency i ^ m) =
        (polynomials i).eval (m : ℂ) * frequency i ^ m * (ρ : ℂ) ^ m by ring]
      push_cast
      rw [mul_div_mul_right _ _ (pow_ne_zero m radiusNonzero)]
    rw [normalizeFull, Complex.div_ofReal_im, sumIsReal m, zero_div]

  -- On the circle only the degree-d coefficient survives; off it every term decays.
  have errorTendsToZero : Tendsto (fun m : ℕ => ∑ i,
      ((polynomials i).eval (m : ℂ) * frequency i ^ m / (m : ℂ) ^ d -
        if i ∈ circle then amplitude i * frequency i ^ m else 0)) atTop (𝓝 0) := by
    rw [show (0 : ℂ) = ∑ _ : Fin size, (0 : ℂ) by simp]
    refine tendsto_finsetSum _ fun i _ => ?_
    split_ifs with member
    · have polynomialError := (scaledPolynomialTendsToCoefficient (degreeLeMax i member)).sub_const
        (amplitude i)
      have atZero : (polynomials i).coeff d - amplitude i = 0 := sub_self _
      rw [atZero] at polynomialError
      rw [tendsto_zero_iff_norm_tendsto_zero] at polynomialError ⊢
      refine polynomialError.congr fun m => ?_
      rw [show (polynomials i).eval (m : ℂ) * frequency i ^ m / (m : ℂ) ^ d -
        amplitude i * frequency i ^ m =
          ((polynomials i).eval (m : ℂ) / (m : ℂ) ^ d - amplitude i) * frequency i ^ m by ring,
        norm_mul, norm_pow, unitFrequency i member, one_pow, mul_one]
    · simpa using scaledPolynomialTimesSubunitPowerTendsToZero
        (P := polynomials i) (subunitFrequency i member) d
  have normalizedError : Tendsto (fun m : ℕ => scaledFull m - leading m) atTop (𝓝 0) := by
    refine errorTendsToZero.congr fun m => ?_
    simp only [Finset.sum_sub_distrib, Finset.sum_ite_mem, Finset.univ_inter, scaledFull, leading]
  have leadingImaginaryVanishes : Tendsto (fun m : ℕ => (leading m).im) atTop (𝓝 0) := by
    have projectedError := ((Complex.continuous_im.tendsto 0).comp normalizedError).neg
    rw [Complex.zero_im, neg_zero] at projectedError
    refine projectedError.congr fun m => ?_
    simp only [Function.comp_apply, Complex.sub_im, scaledFullReal, zero_sub, neg_neg]
  have distinctFrequencies : Function.Injective frequency := fun _ _ equal =>
    distinctBases ((div_left_inj' radiusNonzero).mp equal)
  have nonzeroAmplitude : ∃ i ∈ circle, amplitude i ≠ 0 := by
    refine ⟨maxDegreeIndex, onCircle, ?_⟩
    change (polynomials maxDegreeIndex).coeff d ≠ 0
    rw [← maxDegree]
    exact fun zeroLeading => polynomialsNonzero _ (Polynomial.leadingCoeff_eq_zero.mp zeroLeading)
  obtain ⟨i, member, constantFrequency, coefficientNonzero⟩ :=
    nonzeroConstantFrequency circle amplitude frequency distinctFrequencies unitFrequency
      leadingRealNonnegative leadingImaginaryVanishes nonzeroAmplitude
  have realRoot : bases i = (ρ : ℂ) := (div_eq_one_iff_eq radiusNonzero).mp constantFrequency
  change (polynomials i).coeff d ≠ 0 at coefficientNonzero
  exact ⟨i, realRoot, le_antisymm (degreeLeMax i member) (le_natDegree_of_ne_zero coefficientNonzero)⟩

-- Project 03 · P.M12567 · lines 256–260 · adapted
theorem realDominantRootExistsViaCesaro : RealDominantRootExists := by
  intro order height coefficients sequence _ residue _ size bases polynomials classForm
    nonempty notOscillating
  obtain ⟨distinctBases, basesNonzero, polynomialsNonzero, expansion⟩ := classForm
  have sumIsReal (m : ℕ) : (exponentialPolynomialValue bases polynomials m).im = 0 := by
    rw [← expansion m, Complex.intCast_im]
  exact realDominantRootOfNonoscillatingRealSum distinctBases basesNonzero polynomialsNonzero
    sumIsReal nonempty notOscillating

end SkolemPositivityTeaching
