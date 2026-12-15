import P.Roth.E.EffectiveCutoffComputability
import P.Roth.C.ConjugateTorusParametrization
import P.Roth.F.FormHeightOfBoundedAlgebraicIntegers
import SkolemPositivity.OscillatingNegativityWindows
import SkolemPositivity.EffectiveSignThreshold
import SkolemPositivity.EffectiveAlgebraicData
import SkolemPositivity.ClassFormUniqueness
import SkolemPositivity.ClassFormDecomposition
import SkolemPositivity.CoefficientIndependence

/-!
# A uniform nonnegativity cutoff for stable residue classes

Stability promises that the dominant part is nonnegative beyond some real
cutoff, but that promise does not give a computable cutoff. The torus
representation turns it into eventual nonnegativity of real Laurent
polynomials on a compact torus, separately for each phase and parity.
Their minima cannot cross from negative to nonnegative above the last
root of the elimination polynomial. Bounds on the algebraic data
give a uniform bound on that root. The final cutoff also includes the
sign-agreement threshold, which transfers the conclusion from the
dominant part to the recurrence.

Source: Levent Alpöge, Anonymous and Claude, project-03, P.M74638.
The cutoff proof retains its source type and separates the algebraic lift,
the torus cutoff, its uniform bound, and the sign transfer. The final assembly
takes the two proven arithmetic estimates as explicit inputs to avoid
importing their proofs here.
The reversible reading is `Edition/P/Roth/E/EffectiveStableThreshold.lean`.
-/

noncomputable section

namespace SkolemPositivityTeaching

open ArithmeticCore.Roth2.Positivity2 ArithmeticCore.Roth2.Subspace2 Polynomial

-- Project 03 · P.M74638 · lines 16–127 · adapted
/-- Any bounds for the algebraic data and eventual sign agreement determine a
cutoff that works for every stable class of the given order and input height. -/
theorem stableCutoffFromBounds
    (coefficientUniqueness : ExpPolyVanishingUnique) (canonicalClasses : ClassFormCanonical)
    {B N : ℕ → ℕ → ℕ} (dataBound : AlgebraicDataBoundWith B)
    (signAgreement : StrictDominantSignAgreement N) :
    NonnegCaseThreshold (effectiveCutoffBound B N) := by
  intro order inputHeight coefficients sequence bounded residue residueInRange
    size bases polynomials classForm stable index pastCutoff
  classical
  -- The empty expansion gives the zero sequence on this class.
  rcases Nat.eq_zero_or_pos size with empty | nonempty
  · subst size
    have complexValueZero := classForm.2.2.2 index
    rw [exponentialPolynomialValue, Finset.univ_eq_empty, Finset.sum_empty] at complexValueZero
    have valueZero : sequence (skolemResiduePeriod order * index + residue) = 0 := by
      exact_mod_cast complexValueZero
    simp [valueZero]

  -- Lift the given class form to the number field carrying the algebraic bounds.
  -- Uniqueness lets us match each term to the bounded integral representation.
  obtain ⟨K, _, _, σ, conjugate, fieldDegreeBound, respectsConjugation, boundedClass⟩ :=
    dataBound order inputHeight coefficients sequence bounded
  obtain ⟨_, integralBases, integralPolynomials, denominator, _, denominatorHouse,
      basesHouse, coefficientsHouse, integralClassForm⟩ := boundedClass residue residueInRange
  have matchingTerm (i : Fin size) : ∃ j, σ (integralBases j) = bases i ∧
      C (σ denominator)⁻¹ * (integralPolynomials j).map σ = polynomials i := by
    exact matchExponentialPolynomialTerm coefficientUniqueness classForm.1 classForm.2.1
      classForm.2.2.1 integralClassForm.1 integralClassForm.2.1
      (fun m => (classForm.2.2.2 m).symm.trans (integralClassForm.2.2.2 m)) i
  choose liftIndex baseMatches polynomialMatches using matchingTerm
  let liftedBases (i : Fin size) : K := integralBases (liftIndex i)
  let liftedPolynomials (i : Fin size) : K[X] := C denominator⁻¹ * integralPolynomials (liftIndex i)
  have mapBases : (fun i => σ (liftedBases i)) = bases :=
    funext baseMatches
  have mapPolynomials : (fun i => (liftedPolynomials i).map σ) = polynomials := by
    funext i
    unfold liftedPolynomials
    rw [Polynomial.map_mul, map_C, map_inv₀]
    exact polynomialMatches i
  have liftedBasesNonzero (i : Fin size) : liftedBases i ≠ 0 := by
    intro rootZero
    apply classForm.2.1 i
    rw [← congrFun mapBases i, rootZero, map_zero]

  -- A house bound b on an algebraic integer gives log-height at most b:
  -- pad the house to b + 1 and use log(b + 1) ≤ b. Dividing a coefficient
  -- by the common denominator adds at most one more copy of this bound.
  let house := B order inputHeight
  let heightBudget := 2 * house
  have houseNonneg : 0 ≤ (house : ℝ) := Nat.cast_nonneg house
  have logHeightBound (x : K) (integralWithHouse : IsIntegralWithHouseBound (house : ℝ) x) :
      scalarHeight x ≤ (house : ℝ) := by
    have paddedHouse : IsIntegralWithHouseBound ((house : ℝ) + 1) x :=
      ⟨integralWithHouse.1, fun embedding => (integralWithHouse.2 embedding).trans (by linarith)⟩
    have vectorHeight := form_height_le_log_of_house_bound K 1 ((house : ℝ) + 1)
      ![x] (by linarith) (fun j => by fin_cases j; exact paddedHouse)
    change formHeight2 ![x] ≤ (house : ℝ)
    have logLeHouse := Real.log_le_sub_one_of_pos (by positivity : 0 < (house : ℝ) + 1)
    linarith
  have mulHeight (x y : K) : scalarHeight (x * y) ≤ scalarHeight x + scalarHeight y :=
    (scalar_height_bounds_of_identities normalized_log_height_identities K x y).1
  have invHeight (x : K) : scalarHeight x⁻¹ = scalarHeight x := by
    simpa using height_zpow_of_logHeight_bridge normalized_log_height_identities K x (-1)
  have twiceHouse : (heightBudget : ℝ) = (house : ℝ) + (house : ℝ) := by
    dsimp [heightBudget]
    push_cast
    ring
  have liftedBaseHeight (i : Fin size) : scalarHeight (liftedBases i) ≤ (heightBudget : ℝ) := by
    calc
      _ ≤ (house : ℝ) := logHeightBound _ (basesHouse (liftIndex i))
      _ ≤ (heightBudget : ℝ) := by rw [twiceHouse]; linarith
  have liftedCoefficientHeight (i : Fin size) (j : ℕ) :
      scalarHeight ((liftedPolynomials i).coeff j) ≤ (heightBudget : ℝ) := by
    unfold liftedPolynomials
    rw [coeff_C_mul, twiceHouse]
    calc
      _ ≤ scalarHeight denominator⁻¹ + scalarHeight ((integralPolynomials (liftIndex i)).coeff j) :=
        mulHeight _ _
      _ = scalarHeight denominator + scalarHeight ((integralPolynomials (liftIndex i)).coeff j) := by
        rw [invHeight]
      _ ≤ _ := add_le_add (logHeightBound _ denominatorHouse)
        (logHeightBound _ (coefficientsHouse (liftIndex i) j))

  -- Each term consumes at least one unit of the total multiplicity, and the
  -- degree of each polynomial is bounded by the same budget.
  have multiplicityLeOrder := (canonicalClasses order inputHeight coefficients sequence
    bounded residue residueInRange size bases polynomials classForm).1
  have sizeLeOrder : size ≤ order := by
    have countLeMultiplicity : ∑ _i : Fin size, 1 ≤ ∑ i, ((polynomials i).natDegree + 1) :=
      Finset.sum_le_sum fun i _ => Nat.le_add_left 1 _
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
      at countLeMultiplicity
    exact countLeMultiplicity.trans multiplicityLeOrder
  have liftedDegreeLeOrder : (Finset.univ.sup fun i => (liftedPolynomials i).natDegree) ≤ order := by
    refine Finset.sup_le ?_
    intro i _
    have degreePlusOneLeMultiplicity : (polynomials i).natDegree + 1 ≤
        ∑ j, ((polynomials j).natDegree + 1) :=
      Finset.single_le_sum (f := fun j => (polynomials j).natDegree + 1)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    have sameDegree : (liftedPolynomials i).natDegree = (polynomials i).natDegree := by
      rw [← congrFun mapPolynomials i, natDegree_map_eq_of_injective σ.injective]
    rw [sameDegree]
    exact (Nat.le_succ _).trans (degreePlusOneLeMultiplicity.trans multiplicityLeOrder)

  obtain ⟨period, torusPolynomials, exponents, _, periodPositive, -, -, exponentsBounded,
      torusCoefficientsBounded, torusDegreesBounded, torusValueReal, -,
      torusNonnegGivesDominantNonneg, stableGivesEventualTorusNonneg⟩ :=
    exists_torus_form_of_expPoly σ conjugate respectsConjugation size heightBudget
      liftedBases liftedPolynomials liftedBasesNonzero liftedBaseHeight liftedCoefficientHeight
  rw [mapBases, mapPolynomials] at torusNonnegGivesDominantNonneg stableGivesEventualTorusNonneg

  -- Above the eliminant's root bound, eventual torus nonnegativity already
  -- holds at every real argument. The same root bound serves all phases and parities.
  let fieldDegree := Module.finrank ℚ K
  let exponentBound (terms degree : ℕ) :=
    factorialPowBound terms (boxSizeBound terms degree (2 * heightBudget * torsionBound2 degree))
  let torusHeight (degree : ℕ) := 2 * heightBudget + 2 * heightBudget * torsionBound2 degree + 2
  let eliminantBound (terms degree : ℕ) :=
    eliminationRootBound degree terms (2 * terms) (exponentBound terms degree) order
      (torusHeight degree)
  let rootBound := eliminantBound size fieldDegree
  have torusNonnegativePastBound (phase parity : ℕ) (phaseInRange : phase < period)
      (parityInRange : parity < 2) (x : ℝ) (pastRoots : (rootBound : ℝ) < x)
      (point : Fin size → ℂ) (onTorus : IsOnUnitTorus point) :
      0 ≤ (laurentPolyEval (fun i => (torusPolynomials phase parity i).eval₂ σ (x : ℂ))
        exponents point).re := by
    have eliminantNonzero (y : ℝ) (above : (rootBound : ℝ) < y) :
        (torusEliminationPolynomial (exponentBound size fieldDegree)
          (torusPolynomials phase parity) exponents).eval₂ σ (y : ℂ) ≠ 0 :=
      torusElimination_eval_ne_zero σ (exponentBound size fieldDegree) order
        (torusHeight fieldDegree) (torusPolynomials phase parity) exponents exponentsBounded
        (fun i => (torusDegreesBounded phase parity i).trans liftedDegreeLeOrder)
        (torusCoefficientsBounded phase parity phaseInRange parityInRange) above
    exact torus_nonneg_of_eliminant_ne_zero (exponentBound size fieldDegree)
      (torusPolynomials phase parity) exponents exponentsBounded σ (torusValueReal phase parity)
        eliminantNonzero (stableGivesEventualTorusNonneg stable phase parity) pastRoots onTorus

  -- The computable cutoff takes the supremum over all allowed sizes and
  -- field degrees, so it covers our particular root bound.
  have localBoundLeUniform : rootBound ≤ uniformCutoffBound order house := by
    change eliminantBound size fieldDegree ≤ (Finset.range (order + 1)).sup
      (fun terms => (Finset.range (order.factorial + 1)).sup (eliminantBound terms))
    have degreeInRange : fieldDegree ∈ Finset.range (order.factorial + 1) :=
      Finset.mem_range.mpr (Nat.lt_succ_of_le fieldDegreeBound)
    have sizeInRange : size ∈ Finset.range (order + 1) :=
      Finset.mem_range.mpr (Nat.lt_succ_of_le sizeLeOrder)
    calc
      _ ≤ (Finset.range (order.factorial + 1)).sup (eliminantBound size) :=
        Finset.le_sup (f := eliminantBound size) degreeInRange
      _ ≤ _ := Finset.le_sup (f := fun terms =>
        (Finset.range (order.factorial + 1)).sup (eliminantBound terms)) sizeInRange
  have pastBothBounds : max (N order inputHeight) (uniformCutoffBound order house + 1) ≤ index :=
    pastCutoff
  have uniformPlusOneLeIndex : uniformCutoffBound order house + 1 ≤ index :=
    (le_max_right _ _).trans pastBothBounds
  have rootBoundLtIndex : (rootBound : ℝ) < (index : ℝ) := by
    exact_mod_cast ((Nat.lt_succ_of_le localBoundLeUniform).trans_le uniformPlusOneLeIndex)

  -- Recover the chosen index from its parity and its half-index modulo the torus period.
  have dominantNonnegative : 0 ≤ realDominantPart bases polynomials index index := by
    let q := index / 2 / period
    let phase := index / 2 % period
    let parity := index % 2
    have indexSplit : 2 * (period * q + phase) + parity = index := by
      dsimp [q, phase, parity]
      rw [Nat.div_add_mod (index / 2) period, Nat.div_add_mod index 2]
    have phaseInRange : phase < period := Nat.mod_lt _ periodPositive
    have parityInRange : parity < 2 := Nat.mod_lt index (by decide)
    have nonnegativeAtSplit := torusNonnegGivesDominantNonneg phase parity q (index : ℝ)
      (torusNonnegativePastBound phase parity phaseInRange parityInRange
        (index : ℝ) rootBoundLtIndex)
    rwa [indexSplit] at nonnegativeAtSplit
  have signThresholdLeIndex : N order inputHeight ≤ index :=
    (le_max_left _ _).trans pastBothBounds
  have positiveProduct := signAgreement order inputHeight coefficients sequence bounded
    residue residueInRange size bases polynomials classForm nonempty index signThresholdLeIndex
  by_contra notNonnegative
  have negativeTerm : sequence (skolemResiduePeriod order * index + residue) < 0 :=
    lt_of_not_ge notNonnegative
  have termNonpositive : (sequence (skolemResiduePeriod order * index + residue) : ℝ) ≤ 0 := by
    exact_mod_cast negativeTerm.le
  exact (not_lt_of_ge (mul_nonpos_of_nonpos_of_nonneg termNonpositive dominantNonnegative))
    positiveProduct

-- Project 03 · P.M74638 · lines 129–134 · adapted
/-- Combine the computable cutoff functions without reconstructing the
canonical classes and sign estimate already available to the caller. -/
theorem computableStableCutoffFromSharedEstimates
    (independence : ExpPolyVanishingUnique)
    (canonicalClasses : ClassFormCanonical)
    (effectiveData : AlgebraicDataBoundEffective)
    (signThreshold : ComputableSignAgreementThreshold) : StableThresholdEffective := by
  obtain ⟨N, computableSignBound, signAgreement⟩ := signThreshold
  obtain ⟨B, computableDataBound, dataBound⟩ := effectiveData
  refine ⟨effectiveCutoffBound B N,
    computable_effective_cutoff_bound computableDataBound computableSignBound, ?_⟩
  exact stableCutoffFromBounds independence canonicalClasses dataBound signAgreement

/-- Standalone specialization from the same two archive arithmetic inputs. -/
theorem existsComputableStableCutoffFromArithmetic
    (infinitePlaceBounds : ComputableInfinitePlaceSumBounds)
    (discriminantBounds : ComputableGeneratorDiscriminantBounds) :
    StableThresholdEffective := by
  have canonicalClasses : ClassFormCanonical :=
    classFormCanonicalOfUniqueness complexExponentialPolynomialsIndependent existsClassFormDecomposition
  have effectiveData : AlgebraicDataBoundEffective := effectiveAlgebraicClassDataBound
  have signThreshold : ComputableSignAgreementThreshold :=
    computableSignAgreementFromArithmetic infinitePlaceBounds discriminantBounds
      canonicalClasses effectiveData
  exact computableStableCutoffFromSharedEstimates complexExponentialPolynomialsIndependent
    canonicalClasses effectiveData signThreshold

end SkolemPositivityTeaching
