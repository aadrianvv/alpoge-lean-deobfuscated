import P.Roth.C.CombinedGapThresholdComputability
import P.Roth.S.SubspaceDominantLowerBound
import P.Roth.C.ConjugateNormGap
import P.Roth.I.IntegerRootCoefficientBound
import P.Roth.E.EmbeddingNormHeightLowerBound
import P.Roth.F.FormHeightOfBoundedAlgebraicIntegers

/-!
# A strict norm gap between the dominant sum and the remainder

For an exponential polynomial over a number field, fix an embedding and a
largest base modulus `ρ`. Each smaller modulus is at most `(1 - 1/G) * ρ`
for an explicit positive `G`. If `X` bounds the embedded polynomial values
at index `m`, the remainder is at most `k * X * exp (-m/G) * ρ^m`.

A lower bound for the dominant *sum* is not a termwise estimate. With several
dominant terms, cancellation is controlled by the imported infinite-place sum
bound. With just one term, an embedding-norm lower bound suffices. The common
cutoff makes the polynomial factor small enough in both cases.

Adapted from project-03, P.M05402. The six declarations retain their source
types. The adapted proof uses the same numerical bounds and exposes the
nondominant sum, the cutoff requirements and the two dominant lower bounds.
Its imported arithmetic tools are `conjugate_norm_gap`,
`integer_root_abs_le_of_coeff_bound`, `exp_neg_degree_mul_height_le_norm`,
`form_height_le_log_of_house_bound`, and `expSum_lower_bound_of_term`.
The original is reversible from `Edition/P/Roth/D/DominantModulusEventualDominance.lean`.
-/

namespace SkolemPositivityTeaching

open ArithmeticCore.Roth2.Positivity2 ArithmeticCore.Roth2.Subspace2 Polynomial

-- Project 03 · P.M05402 · lines 11–33 · adapted
theorem integralEvalHouseBound {K : Type} [Field K] {degree B : ℕ} (p : K[X])
    (degreeBound : p.natDegree ≤ degree)
    (coefficientBound : ∀ j, IsIntegralWithHouseBound ((B : ℝ) + 1) (p.coeff j)) (m : ℕ) :
    IsIntegralWithHouseBound ((degree + 1) * ((B : ℝ) + 1) * ((m : ℝ) + 1) ^ degree)
      (p.eval (m : K)) := by
  have evalAsSum : p.eval (m : K) =
      ∑ j ∈ Finset.range (degree + 1), p.coeff j * (m : K) ^ j :=
    Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le degreeBound) _
  rw [evalAsSum]
  constructor
  · exact IsIntegral.sum _ fun j _ => (coefficientBound j).1.mul ((isIntegral_natCast m).pow j)
  · intro σ
    rw [map_sum]
    have monomialBound (j : ℕ) (jInRange : j ∈ Finset.range (degree + 1)) :
        ‖σ (p.coeff j * (m : K) ^ j)‖ ≤ ((B : ℝ) + 1) * ((m : ℝ) + 1) ^ degree := by
      rw [map_mul, map_pow, map_natCast, norm_mul, norm_pow, Complex.norm_natCast]
      have powerBound : (m : ℝ) ^ j ≤ ((m : ℝ) + 1) ^ degree := by
        calc
          (m : ℝ) ^ j ≤ ((m : ℝ) + 1) ^ j :=
            pow_le_pow_left₀ (Nat.cast_nonneg _) (by linarith) _
          _ ≤ ((m : ℝ) + 1) ^ degree :=
            pow_le_pow_right₀ (by linarith [Nat.cast_nonneg (α := ℝ) m])
              (Nat.lt_succ_iff.mp (Finset.mem_range.mp jInRange))
      exact mul_le_mul ((coefficientBound j).2 σ) powerBound (by positivity) (by positivity)
    calc
      ‖∑ j ∈ Finset.range (degree + 1), σ (p.coeff j * (m : K) ^ j)‖
          ≤ ∑ j ∈ Finset.range (degree + 1), ‖σ (p.coeff j * (m : K) ^ j)‖ :=
        norm_sum_le _ _
      _ ≤ ∑ _j ∈ Finset.range (degree + 1), ((B : ℝ) + 1) * ((m : ℝ) + 1) ^ degree :=
        Finset.sum_le_sum monomialBound
      _ = (degree + 1) * ((B : ℝ) + 1) * ((m : ℝ) + 1) ^ degree := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        push_cast
        ring

-- Project 03 · P.M05402 · lines 35–44 · adapted
theorem embeddingNormFromHouseBound {K : Type} [Field K] [NumberField K]
    (σ : K →+* ℂ) {X : ℝ} {a : K} (houseAtLeastOne : 1 ≤ X)
    (houseBound : IsIntegralWithHouseBound X a) (nonzero : a ≠ 0) :
    (X ^ Module.finrank ℚ K)⁻¹ ≤ ‖σ a‖ := by
  have heightBound : formHeight2 ![a] ≤ Real.log X :=
    form_height_le_log_of_house_bound K 1 X ![a] houseAtLeastOne fun j => by
      fin_cases j
      simpa using houseBound
  have housePowerPos : 0 < X ^ Module.finrank ℚ K := pow_pos (zero_lt_one.trans_le houseAtLeastOne) _
  calc
    (X ^ Module.finrank ℚ K)⁻¹ ≤
        Real.exp (-((Module.finrank ℚ K : ℝ) * formHeight2 ![a])) := by
      rw [← Real.exp_log housePowerPos, ← Real.exp_neg, Real.log_pow]
      exact Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left heightBound (Nat.cast_nonneg _)))
    _ ≤ ‖σ a‖ := exp_neg_degree_mul_height_le_norm K σ a nonzero

-- Project 03 · P.M05402 · lines 46–76 · adapted
/-- Use one part of the exponential for the power of m and the other for its prefactor. -/
theorem polynomialLtExponentialAtCutoff {c multiplier exponent gap m : ℕ}
    (gapPositive : 0 < gap)
    (pastCutoff : 4 * gap * (multiplier * c * (4 * gap) ^ exponent * exponent.factorial) + 1 ≤ m) :
    (multiplier : ℝ) * c * ((m : ℝ) + 1) ^ exponent < Real.exp (m / (2 * gap)) := by
  have gapRealPositive : (0 : ℝ) < gap := by exact_mod_cast gapPositive
  set prefactor : ℝ := (multiplier : ℝ) * c * (4 * gap) ^ exponent * exponent.factorial
    with prefactorDef
  let plusPart : ℝ := ((m : ℝ) + 1) / (4 * gap)
  let minusPart : ℝ := ((m : ℝ) - 1) / (4 * gap)
  have prefactorCutoff : 4 * gap * prefactor + 1 ≤ (m : ℝ) := by
    rw [prefactorDef]
    exact_mod_cast pastCutoff
  have plusPartNonnegative : 0 ≤ plusPart := by dsimp [plusPart]; positivity
  have powerOverFactorial := Real.pow_div_factorial_le_exp _ plusPartNonnegative exponent
  dsimp [plusPart] at powerOverFactorial
  rw [div_pow, div_div, div_le_iff₀ (by positivity)] at powerOverFactorial
  have polynomialLePrefactor :
      (multiplier : ℝ) * c * ((m : ℝ) + 1) ^ exponent ≤ prefactor * Real.exp plusPart := by
    calc
      (multiplier : ℝ) * c * ((m : ℝ) + 1) ^ exponent
          ≤ (multiplier : ℝ) * c * (Real.exp plusPart * ((4 * gap) ^ exponent * exponent.factorial)) :=
        mul_le_mul_of_nonneg_left powerOverFactorial (by positivity)
      _ = prefactor * Real.exp plusPart := by rw [prefactorDef]; ring
  have prefactorLtExp : prefactor < Real.exp minusPart := by
    have prefactorLeMinusPart : prefactor ≤ minusPart := by
      dsimp [minusPart]
      rw [le_div_iff₀ (by positivity)]
      linarith
    exact prefactorLeMinusPart.trans_lt
      (show minusPart < Real.exp minusPart by linarith [Real.add_one_le_exp minusPart])
  have splitExponent : Real.exp minusPart * Real.exp plusPart = Real.exp (m / (2 * gap)) := by
    rw [← Real.exp_add]
    congr 1
    dsimp [minusPart, plusPart]
    field_simp
    ring
  exact polynomialLePrefactor.trans_lt
    ((mul_lt_mul_of_pos_right prefactorLtExp (Real.exp_pos plusPart)).trans_eq splitExponent)

-- Project 03 · P.M05402 · lines 78–81 · adapted
theorem expHeightBoundLeFactorialGap {fieldDegree order B : ℕ}
    (degreeBound : fieldDegree ≤ order.factorial) :
    expHeightBound fieldDegree (B + 1) ≤ factorialGapBound order B := by
  unfold factorialGapBound expHeightBound
  have exponentBound : fieldDegree * (4 * (B + 1) + 1) ≤
      order.factorial * (4 * (B + 1) + 1) := Nat.mul_le_mul_right _ degreeBound
  exact Nat.mul_le_mul_left 2 (Nat.pow_le_pow_right (by norm_num) exponentBound)

-- Project 03 · P.M05402 · lines 83–85 · adapted
theorem factorialGapPositive (order B : ℕ) : 0 < factorialGapBound order B := by
  unfold factorialGapBound expHeightBound
  positivity

-- Project 03 · P.M05402 · lines 87–281 · adapted
theorem dominantNumeratorOutweighsRemainder
    {sumBound : ℕ → ℕ → ℕ → ℕ → ℕ} {discriminantBound : ℕ → ℕ → ℕ}
    (sumEstimate : InfinitePlaceExponentialSumBounds sumBound)
    (discriminantEstimate : GeneratorDiscriminantBounds discriminantBound)
    {K : Type} [Field K] [NumberField K]
    (σ : K →+* ℂ) (conjugateLift : K →+* K) (liftSpec : ∀ x, σ (conjugateLift x) = starRingEnd ℂ (σ x))
    {order B count : ℕ}
    (bases : Fin count → K) (polynomials : Fin count → K[X]) (countBound : count ≤ order)
    (fieldDegreeBound : Module.finrank ℚ K ≤ order.factorial) (nondegenerate : hasNondegenerateBases bases)
    (nonzeroPolynomials : ∀ i, polynomials i ≠ 0) (degreeBound : ∀ i, (polynomials i).natDegree ≤ order)
    (basesHouse : ∀ i, IsIntegralWithHouseBound ((B : ℝ) + 1) (bases i))
    (coefficientsHouse : ∀ i j, IsIntegralWithHouseBound ((B : ℝ) + 1) ((polynomials i).coeff j))
    {ρ : ℝ} (modulusAttained : ∃ i, ‖σ (bases i)‖ = ρ) (modulusBound : ∀ i, ‖σ (bases i)‖ ≤ ρ)
    (m : ℕ) (pastCutoff : combinedGapThreshold sumBound discriminantBound order B ≤ m) :
    ‖∑ i ∈ Finset.univ.filter (fun i => ¬ ‖σ (bases i)‖ = ρ),
        σ ((polynomials i).eval (m : K)) * σ (bases i) ^ m‖ <
      ‖∑ i ∈ Finset.univ.filter (fun i => ‖σ (bases i)‖ = ρ),
        σ ((polynomials i).eval (m : K)) * σ (bases i) ^ m‖ := by
  classical
  obtain ⟨largest, largestModulus⟩ := modulusAttained
  have modulusPositive : 0 < ρ :=
    largestModulus ▸ norm_pos_iff.mpr ((map_ne_zero σ).mpr (nondegenerate.1 largest))
  have indexNonnegative : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have houseAtLeastOne : (1 : ℝ) ≤ (B : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) B]
  have logHouseBound : Real.log ((B : ℝ) + 1) ≤ B := by
    have h := Real.log_le_sub_one_of_pos (zero_lt_one.trans_le houseAtLeastOne)
    linarith
  set gap := factorialGapBound order B with gapDef
  have gapPositive : 0 < gap := factorialGapPositive order B
  have gapRealPositive : (0 : ℝ) < gap := by exact_mod_cast gapPositive
  set valueBound : ℝ := (order + 1) * ((B : ℝ) + 1) * ((m : ℝ) + 1) ^ order with valueBoundDef
  have valueBoundAtLeastOne : 1 ≤ valueBound := by
    have orderFactor : (1 : ℝ) ≤ (order : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) order]
    have powerFactor : (1 : ℝ) ≤ ((m : ℝ) + 1) ^ order := one_le_pow₀ (by linarith)
    exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le orderFactor houseAtLeastOne)
      powerFactor
  have evalHouse (i : Fin count) : IsIntegralWithHouseBound valueBound ((polynomials i).eval (m : K)) :=
    integralEvalHouseBound (polynomials i) (degreeBound i) (coefficientsHouse i) m

  -- Lines 116–123. The cutoff is beyond all possible integer roots of the polynomials.
  have rootCutoff : B + 4 ≤ m := le_trans (by unfold combinedGapThreshold; omega) pastCutoff
  have evalNonzero (i : Fin count) : (polynomials i).eval (m : K) ≠ 0 := by
    intro root
    have rootBound := integer_root_abs_le_of_coeff_bound K ((B : ℝ) + 1) (polynomials i)
      (nonzeroPolynomials i) houseAtLeastOne (coefficientsHouse i) (m : ℤ) (by simpa using root)
    rw [Int.cast_natCast, abs_of_nonneg indexNonnegative] at rootBound
    have pastRoots : (B : ℝ) + 4 ≤ m := by exact_mod_cast rootCutoff
    linarith only [rootBound, pastRoots]

  let summand (i : Fin count) := σ ((polynomials i).eval (m : K)) * σ (bases i) ^ m
  let dominantIndices := Finset.univ.filter (fun i => ‖σ (bases i)‖ = ρ)
  let remainingIndices := Finset.univ.filter (fun i => ¬ ‖σ (bases i)‖ = ρ)
  change ‖∑ i ∈ remainingIndices, summand i‖ < ‖∑ i ∈ dominantIndices, summand i‖

  -- Lines 124–173. A strict modulus inequality gives a uniform multiplicative gap.
  have baseHeightBound (i : Fin count) : scalarHeight (bases i) ≤ ((B + 1 : ℕ) : ℝ) := by
    have heightFromHouse := form_height_le_log_of_house_bound K 1 ((B : ℝ) + 1) ![bases i]
      houseAtLeastOne fun j => by
        fin_cases j
        simpa using basesHouse i
    unfold scalarHeight
    push_cast
    linarith only [heightFromHouse, logHouseBound]
  have actualGapPositive : (0 : ℝ) < expHeightBound (Module.finrank ℚ K) (B + 1) :=
    Nat.cast_pos.mpr (by unfold expHeightBound; positivity)
  have uniformGapBound : (expHeightBound (Module.finrank ℚ K) (B + 1) : ℝ) ≤ gap := by
    exact_mod_cast expHeightBoundLeFactorialGap fieldDegreeBound
  let decayBase : ℝ := 1 - 1 / (gap : ℝ)
  have decayBaseNonnegative : 0 ≤ decayBase := by
    dsimp [decayBase]
    rw [sub_nonneg, div_le_one gapRealPositive]
    exact_mod_cast gapPositive
  have smallerModulusBound (i : Fin count) (remaining : i ∈ remainingIndices) :
      ‖σ (bases i)‖ ≤ decayBase * ρ := by
    have differs : ‖σ (bases i)‖ ≠ ρ := (Finset.mem_filter.mp remaining).2
    have strictlySmaller : ‖σ (bases i)‖ < ‖σ (bases largest)‖ :=
      largestModulus ▸ lt_of_le_of_ne (modulusBound i) differs
    have actualGap := conjugate_norm_gap K σ conjugateLift liftSpec (bases i) (bases largest) (B + 1)
      (nondegenerate.1 i) (nondegenerate.1 largest) (baseHeightBound i) (baseHeightBound largest) strictlySmaller
    rw [largestModulus] at actualGap
    exact actualGap.trans (mul_le_mul_of_nonneg_right
      (sub_le_sub_left (one_div_le_one_div_of_le actualGapPositive uniformGapBound) 1) modulusPositive.le)
  have remainderTermBound (i : Fin count) (remaining : i ∈ remainingIndices) :
      ‖summand i‖ ≤ valueBound * (decayBase * ρ) ^ m := by
    simp only [summand, norm_mul, norm_pow]
    exact mul_le_mul ((evalHouse i).2 σ)
      (pow_le_pow_left₀ (norm_nonneg _) (smallerModulusBound i remaining) _) (by positivity)
      (zero_le_one.trans valueBoundAtLeastOne)
  have decayPowerBound : decayBase ^ m ≤ Real.exp (-(m / gap)) := by
    calc
      decayBase ^ m ≤ Real.exp (-(1 / gap)) ^ m :=
        pow_le_pow_left₀ decayBaseNonnegative (Real.one_sub_le_exp_neg _) _
      _ = Real.exp (-(m / gap)) := by
        rw [← Real.exp_nat_mul]
        congr 1
        ring
  have remainingCountBound : (remainingIndices.card : ℝ) ≤ order := by
    have subcard : remainingIndices.card ≤ count := (Finset.card_filter_le _ _).trans (by simp)
    exact_mod_cast subcard.trans countBound
  have remainderBound : ‖∑ i ∈ remainingIndices, summand i‖ ≤
      (order : ℝ) * valueBound * Real.exp (-(m / gap)) * ρ ^ m := by
    calc
      ‖∑ i ∈ remainingIndices, summand i‖ ≤ ∑ i ∈ remainingIndices, ‖summand i‖ := norm_sum_le _ _
      _ ≤ remainingIndices.card • (valueBound * (decayBase * ρ) ^ m) :=
        Finset.sum_le_card_nsmul _ _ _ remainderTermBound
      _ ≤ (order : ℝ) * (valueBound * (decayBase * ρ) ^ m) := by
        rw [nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right remainingCountBound
          (mul_nonneg (zero_le_one.trans valueBoundAtLeastOne)
            (pow_nonneg (mul_nonneg decayBaseNonnegative modulusPositive.le) _))
      _ ≤ (order : ℝ) * (valueBound * (Real.exp (-(m / gap)) * ρ ^ m)) := by
        rw [mul_pow]
        gcongr
      _ = (order : ℝ) * valueBound * Real.exp (-(m / gap)) * ρ ^ m := by ring

  -- Lines 174–193. Absorb the stronger polynomial factor into half the decay.
  have polynomialCutoff :
      4 * gap * (order * ((order + 1) * (B + 1)) ^ (order.factorial + 1) *
        (4 * gap) ^ (order * (order.factorial + 1)) * (order * (order.factorial + 1)).factorial) + 1 ≤ m :=
    le_trans (by rw [gapDef]; unfold combinedGapThreshold gapCombinationFactor; omega) pastCutoff
  have polynomialLtExp : (order : ℝ) * valueBound ^ (order.factorial + 1) < Real.exp (m / (2 * gap)) := by
    have bound := polynomialLtExponentialAtCutoff gapPositive polynomialCutoff
    have expandPower : valueBound ^ (order.factorial + 1) =
        (((order + 1) * (B + 1)) ^ (order.factorial + 1) : ℕ) *
          ((m : ℝ) + 1) ^ (order * (order.factorial + 1)) := by
      rw [valueBoundDef, mul_pow, pow_mul]
      push_cast
      ring
    rw [expandPower, ← mul_assoc]
    exact bound
  have absorbedPolynomial :
      (order : ℝ) * valueBound ^ (order.factorial + 1) * Real.exp (-(m / gap)) <
        Real.exp (-(m / (2 * gap))) := by
    calc
      _ < Real.exp (m / (2 * gap)) * Real.exp (-(m / gap)) :=
        mul_lt_mul_of_pos_right polynomialLtExp (Real.exp_pos _)
      _ = _ := by
        rw [← Real.exp_add]
        congr 1
        field_simp
        ring

  have largestInDominant : largest ∈ dominantIndices := Finset.mem_filter.mpr ⟨Finset.mem_univ _, largestModulus⟩
  have dominantNonempty : 1 ≤ dominantIndices.card := Finset.card_pos.mpr ⟨largest, largestInDominant⟩
  refine remainderBound.trans_lt ?_
  rcases Nat.lt_or_ge 1 dominantIndices.card with atLeastTwo | atMostOne
  · -- Lines 198–257. Reindex the dominant sum so the many-term bound applies.
    let enumerate : Fin dominantIndices.card → Fin count :=
      fun j => (dominantIndices.equivFin.symm j : Fin count)
    have enumerateInjective : Function.Injective enumerate := fun _ _ same =>
      dominantIndices.equivFin.symm.injective (Subtype.ext same)
    have reindexSum (f : Fin count → ℂ) : ∑ j, f (enumerate j) = ∑ i ∈ dominantIndices, f i := by
      rw [← Finset.sum_coe_sort dominantIndices f]
      exact Equiv.sum_comp dominantIndices.equivFin.symm (fun i => f i)
    let largestIndex := dominantIndices.equivFin ⟨largest, largestInDominant⟩
    have mappedLargest : enumerate largestIndex = largest := by simp [enumerate, largestIndex]
    have dominantCountBound : dominantIndices.card ≤ order :=
      ((Finset.card_filter_le _ _).trans (by simp)).trans countBound
    let lossParameter := 2 * gap * (B + 1)
    have sumBoundLeSup (n : ℕ) (nLeOrder : n ≤ order) (d : ℕ) (dLeFactorial : d ≤ order.factorial) :
        sumBound n order d lossParameter ≤ supAuxGapBound sumBound order B := by
      unfold supAuxGapBound
      exact (Finset.le_sup (f := fun d => sumBound n order d lossParameter)
        (Finset.mem_range.mpr (Nat.lt_succ_of_le dLeFactorial))).trans
          (Finset.le_sup (f := fun n => (Finset.range (order.factorial + 1)).sup
            fun d => sumBound n order d lossParameter)
            (Finset.mem_range.mpr (Nat.lt_succ_of_le nLeOrder)))
    have discriminantBoundLeSup (N : ℕ) (NLeOrder : N ≤ order * (order + 2))
        (d : ℕ) (dLeFactorial : d ≤ order.factorial) :
        discriminantBound N d ≤ supCoeffBound discriminantBound order := by
      unfold supCoeffBound
      exact (Finset.le_sup (f := fun d => discriminantBound N d)
        (Finset.mem_range.mpr (Nat.lt_succ_of_le dLeFactorial))).trans
          (Finset.le_sup (f := fun N => (Finset.range (order.factorial + 1)).sup
            fun d => discriminantBound N d)
            (Finset.mem_range.mpr (Nat.lt_succ_of_le NLeOrder)))
    have manyTermCutoff : (supAuxGapBound sumBound order B : ℝ) *
        (1 + (order + 1) * ((B : ℝ) + 1) + (supCoeffBound discriminantBound order : ℕ) * ((B : ℝ) + 2)) ≤ m := by
      have natCutoff : supAuxGapBound sumBound order B *
          (1 + (order + 1) * (B + 1) + supCoeffBound discriminantBound order * (B + 2)) ≤ m :=
        le_trans (by unfold combinedGapThreshold; omega) pastCutoff
      exact_mod_cast natCutoff
    have reindexedNondegenerate : hasNondegenerateBases (fun j => bases (enumerate j)) :=
      ⟨fun j => nondegenerate.1 (enumerate j), fun _ _ distinct => nondegenerate.2 _ _ (enumerateInjective.ne distinct)⟩
    have lowerFromOneTerm :
        ρ ^ m * Real.exp (-(1 / ((lossParameter : ℝ) + 1)) * m * Real.log ((B : ℝ) + 1)) ≤
          ‖∑ i ∈ dominantIndices, summand i‖ := by
      have lower := expSum_lower_bound_of_term sumEstimate discriminantEstimate σ
        (fun j => bases (enumerate j)) (fun j => polynomials (enumerate j)) atLeastTwo
        dominantCountBound fieldDegreeBound reindexedNondegenerate
        (fun j => degreeBound (enumerate j)) (fun j => basesHouse (enumerate j))
        (fun j l => coefficientsHouse (enumerate j) l) sumBoundLeSup discriminantBoundLeSup m
        manyTermCutoff largestIndex (by rw [mappedLargest]; exact evalNonzero largest)
      change ‖σ (bases (enumerate largestIndex))‖ ^ m *
        Real.exp (-(1 / ((lossParameter : ℝ) + 1)) * m * Real.log ((B : ℝ) + 1)) ≤
          ‖∑ j, summand (enumerate j)‖ at lower
      rw [mappedLargest, largestModulus, reindexSum summand] at lower
      exact lower

    -- The lower bound loses at most exp(-m/(2G)), leaving room for the remainder.
    have lossRateBound : 1 / ((lossParameter : ℝ) + 1) * Real.log ((B : ℝ) + 1) ≤ 1 / (2 * gap) := by
      rw [div_mul_eq_mul_div, one_mul, div_le_div_iff₀ (by dsimp [lossParameter]; positivity) (by positivity)]
      dsimp [lossParameter]
      push_cast
      nlinarith [mul_le_mul_of_nonneg_left logHouseBound (by positivity : (0 : ℝ) ≤ 2 * gap)]
    have expLossBound : Real.exp (-(m / (2 * gap))) ≤
        Real.exp (-(1 / ((lossParameter : ℝ) + 1)) * m * Real.log ((B : ℝ) + 1)) := by
      apply Real.exp_le_exp.mpr
      have reorderLoss : -(1 / ((lossParameter : ℝ) + 1)) * m * Real.log ((B : ℝ) + 1) =
          -(m * (1 / ((lossParameter : ℝ) + 1) * Real.log ((B : ℝ) + 1))) := by ring
      rw [reorderLoss, neg_le_neg_iff]
      calc
        _ ≤ (m : ℝ) * (1 / (2 * gap)) := mul_le_mul_of_nonneg_left lossRateBound indexNonnegative
        _ = m / (2 * gap) := by ring
    have valueLePower : valueBound ≤ valueBound ^ (order.factorial + 1) :=
      le_self_pow₀ valueBoundAtLeastOne (by omega)
    have remainderCoeffLtHalfDecay :
        (order : ℝ) * valueBound * Real.exp (-(m / gap)) < Real.exp (-(m / (2 * gap))) := by
      calc
        _ ≤ (order : ℝ) * valueBound ^ (order.factorial + 1) * Real.exp (-(m / gap)) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left valueLePower (Nat.cast_nonneg _))
            (Real.exp_pos _).le
        _ < _ := absorbedPolynomial
    calc
      _ < Real.exp (-(m / (2 * gap))) * ρ ^ m :=
        mul_lt_mul_of_pos_right remainderCoeffLtHalfDecay (pow_pos modulusPositive _)
      _ ≤ Real.exp (-(1 / ((lossParameter : ℝ) + 1)) * m * Real.log ((B : ℝ) + 1)) * ρ ^ m :=
        mul_le_mul_of_nonneg_right expLossBound (pow_nonneg modulusPositive.le _)
      _ ≤ ‖∑ i ∈ dominantIndices, summand i‖ := by
        rw [mul_comm]
        exact lowerFromOneTerm
  · -- Lines 258–281. The unique dominant term cannot cancel with another.
    obtain ⟨onlyIndex, singletonDominant⟩ := Finset.card_eq_one.mp (le_antisymm atMostOne dominantNonempty)
    have onlyIndexEq : onlyIndex = largest := by
      rw [singletonDominant] at largestInDominant
      exact (Finset.mem_singleton.mp largestInDominant).symm
    have dominantNorm : ‖∑ i ∈ dominantIndices, summand i‖ =
        ‖σ ((polynomials largest).eval (m : K))‖ * ρ ^ m := by
      rw [singletonDominant, Finset.sum_singleton, onlyIndexEq]
      simp only [summand, norm_mul, norm_pow, largestModulus]
    have evalLower : (valueBound ^ order.factorial)⁻¹ ≤ ‖σ ((polynomials largest).eval (m : K))‖ := by
      calc
        _ ≤ (valueBound ^ Module.finrank ℚ K)⁻¹ :=
          inv_anti₀ (by positivity) (pow_le_pow_right₀ valueBoundAtLeastOne fieldDegreeBound)
        _ ≤ _ := embeddingNormFromHouseBound σ valueBoundAtLeastOne (evalHouse largest) (evalNonzero largest)
    have remainderCoeffLtInverse :
        (order : ℝ) * valueBound * Real.exp (-(m / gap)) < (valueBound ^ order.factorial)⁻¹ := by
      rw [inv_eq_one_div, lt_div_iff₀ (by positivity)]
      calc
        _ = (order : ℝ) * valueBound ^ (order.factorial + 1) * Real.exp (-(m / gap)) := by ring
        _ < Real.exp (-(m / (2 * gap))) := absorbedPolynomial
        _ ≤ 1 := Real.exp_le_one_iff.mpr (by rw [neg_nonpos]; positivity)
    calc
      _ < (valueBound ^ order.factorial)⁻¹ * ρ ^ m :=
        mul_lt_mul_of_pos_right remainderCoeffLtInverse (pow_pos modulusPositive _)
      _ ≤ ‖σ ((polynomials largest).eval (m : K))‖ * ρ ^ m :=
        mul_le_mul_of_nonneg_right evalLower (pow_nonneg modulusPositive.le _)
      _ = _ := dominantNorm.symm

end SkolemPositivityTeaching
