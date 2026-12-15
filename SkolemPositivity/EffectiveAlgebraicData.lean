import P.Roth.C.ClassificationProofPlanStatements
import P.Roth.R.RecurrenceSequenceIterationFacts
import P.Roth.S.ShiftOperatorRecurrenceSolutions
import P.Roth.E.ExponentialPolynomialInterpolationBounds
import P.Roth.E.ExponentialPolynomialInitialVanishing
import SkolemPositivity.CoefficientIndependence
import P.Roth.R.RecurrenceRootIntegralityBound
import P.Roth.E.ExponentialPolynomialProgressionBounds
import P.Roth.S.SkolemPeriodAndBoundComputability
import P.Roth.N.NumberFieldTorsionOrderBound

/-!
# A common denominator and bounded algebraic data

Use the splitting field inside `ℂ` of the characteristic polynomial.
Its degree is at most `k!`: an automorphism is determined by its
permutation of the distinct roots. The coefficients are rational, so
complex conjugation preserves the field and the root multiplicities.

For a root `α i` of multiplicity `μ i`, the solutions
`m ↦ m^j * (α i)^m` with `j < μ i` supply `μ i` interpolation columns.
There are `k` columns in all. Bounded interpolation constructs
integral polynomial coefficients and one nonzero denominator `D` that
match `D * u` on the first `k` values. Both sides solve the same
recurrence, so that match extends to all indices.

Passing to a residue class groups roots with equal period-th powers.
The bound on the resulting algebraic data is a sum of three bounds:
one for the denominator, one for the powered roots and one for the
grouped coefficient numerators. It is the bound, not a choice of field
or polynomials, whose computability is asserted.

Source · project-03 · P.M59894, Alpöge–Anonymous–Claude. This adaptation
retains the original statement types and reorganizes the proof by the
splitting field, interpolation, recurrence extension and progression.
The reversible draft is `Edition/P/Roth/E/EffectiveAlgebraicDataBound.lean`.
-/

noncomputable section

namespace SkolemPositivityTeaching

open ArithmeticCore.Roth2.Positivity2 ArithmeticCore.Roth2.Subspace2 Polynomial

-- Project 03 · P.M59894 · lines 17–23 · adapted
theorem characteristicPolynomialMonicAndDegree {k : ℕ} (a : Fin k → ℤ) :
    (recurrenceCharPoly2 a).Monic ∧ (recurrenceCharPoly2 a).natDegree = k := by
  -- Subtracting the recurrence coefficients does not touch the X^k term.
  have lowerDegree := degree_sum_fin_lt (fun i : Fin k => (a i : ℚ))
  refine ⟨monic_X_pow_sub lowerDegree, ?_⟩
  unfold recurrenceCharPoly2
  apply natDegree_eq_of_degree_eq_some
  rw [degree_sub_eq_left_of_degree_lt (by rwa [degree_X_pow]), degree_X_pow]

-- Project 03 · P.M59894 · lines 25–32 · adapted
/-- The state recurrence uses reversed coefficient indices. After reversing,
both characteristic polynomials agree over the target field. -/
theorem reversedCharacteristicPolynomialMap {k : ℕ} (a : Fin k → ℤ)
    (F : Type*) [Field F] [CharZero F] :
    (reverseStateCharacteristicPolynomial k fun i => a (Fin.rev i)).map (Int.castRingHom F) =
      (recurrenceCharPoly2 a).map (algebraMap ℚ F) := by
  unfold reverseStateCharacteristicPolynomial recurrenceCharPoly2
  simp only [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_sum,
    Polynomial.map_mul, Polynomial.map_C, eq_intCast, map_intCast]
  congr 1
  exact Fintype.sum_equiv Fin.revPerm _ _ fun i => by simp

-- Project 03 · P.M59894 · lines 34–40 · adapted
theorem integerRecurrenceCastToReverseState {k : ℕ} {a : Fin k → ℤ} {u : ℕ → ℤ}
    (recurrence : IsLinearRecurrence2 a u) (R : Type*) [CommRing R] :
    SatisfiesReverseStateRecurrence k (fun i => a (Fin.rev i)) fun m => (u m : R) := by
  intro m
  -- Cast the recurrence coefficient-by-coefficient, then reverse the sum.
  simp only
  rw [recurrence m]
  push_cast
  exact Fintype.sum_equiv Fin.revPerm _ _ fun i => by simp

-- Project 03 · P.M59894 · lines 42–48 · adapted
theorem torsionBoundMonotone {a b : ℕ} (degreeLe : a ≤ b) : torsionBound2 a ≤ torsionBound2 b := by
  unfold torsionBound2
  rcases Nat.eq_zero_or_pos b with rfl | positiveB
  · have zeroA : a = 0 := Nat.eq_zero_of_le_zero degreeLe
    subst a
    exact le_rfl
  · have twiceBAtLeastOne : 1 ≤ 2 * b := by omega
    calc
      (2 * a) ^ (a + 1) ≤ (2 * b) ^ (a + 1) := Nat.pow_le_pow_left (by omega) _
      _ ≤ (2 * b) ^ (b + 1) := Nat.pow_le_pow_right twiceBAtLeastOne (Nat.succ_le_succ degreeLe)

-- Project 03 · P.M59894 · lines 50–55 · adapted
/-- The bounded common torsion exponent divides the factorial defining the
Skolem period. Thus taking that power sends every root of unity in the field to one. -/
theorem rootOfUnityKilledBySkolemPeriod {K : Type} [Field K] [NumberField K] {k : ℕ}
    (fieldDegree : Module.finrank ℚ K ≤ k.factorial) {ζ : K}
    (torsion : ∃ m : ℕ, 0 < m ∧ ζ ^ m = 1) : ζ ^ skolemResiduePeriod k = 1 := by
  obtain ⟨exponent, positiveExponent, exponentBound, killsTorsion⟩ := exists_bounded_torsion_exponent K
  have withinPeriodFactorial : exponent ≤ torsionBound2 k.factorial :=
    exponentBound.trans (torsionBoundMonotone fieldDegree)
  obtain ⟨_, periodMultiple⟩ := Nat.dvd_factorial positiveExponent withinPeriodFactorial
  rw [skolemResiduePeriod, periodMultiple, pow_mul, killsTorsion ζ torsion, one_pow]

-- Project 03 · P.M59894 · lines 76–90 · adapted
/-- Permuting the roots embeds the Galois group into a symmetric group. -/
private theorem splittingDegreeAtMostFactorial (f : ℚ[X]) (M : IntermediateField ℚ ℂ)
    [IsSplittingField ℚ M f] : Module.finrank ℚ M ≤ f.natDegree.factorial := by
  rw [(IsSplittingField.algEquiv M f).toLinearEquiv.finrank_eq]
  have : CharZero f.SplittingField :=
    charZero_of_injective_algebraMap (algebraMap ℚ f.SplittingField).injective
  have : Fact ((f.map (algebraMap ℚ f.SplittingField)).Splits) := ⟨SplittingField.splits f⟩
  have : IsGalois ℚ f.SplittingField := { }
  have cardGalois : Nat.card f.Gal = Module.finrank ℚ f.SplittingField :=
    IsGalois.card_aut_eq_finrank ℚ f.SplittingField
  have rootCountLeDegree : Nat.card (f.rootSet f.SplittingField) ≤ f.natDegree := by
    rw [Nat.card_coe_set_eq]
    exact ncard_rootSet_le f _
  calc
    Module.finrank ℚ f.SplittingField = Nat.card f.Gal := cardGalois.symm
    _ ≤ Nat.card (Equiv.Perm (f.rootSet f.SplittingField)) :=
      Nat.card_le_card_of_injective _ (Polynomial.Gal.galActionHom_injective f _)
    _ = (Nat.card (f.rootSet f.SplittingField)).factorial := Nat.card_perm
    _ ≤ f.natDegree.factorial := Nat.factorial_le rootCountLeDegree

-- Project 03 · P.M59894 · lines 57–184 · adapted
theorem existsNumberFieldExpansion {k H : ℕ} {a : Fin k → ℤ} {u : ℕ → ℤ}
    (recurrence : BoundedRecurrenceData k H a u) :
    ∃ (K : Type) (_ : Field K) (_ : NumberField K) (σ : K →+* ℂ) (τ : K →+* K) (n : ℕ)
      (α : Fin n → K) (μ : Fin n → ℕ) (D : K) (P : Fin n → K[X]),
      Module.finrank ℚ K ≤ k.factorial ∧ (∀ x, σ (τ x) = starRingEnd ℂ (σ x)) ∧
      Function.Injective α ∧ (∀ i, α i ≠ 0) ∧ (∀ i, IsIntegralWithHouseBound (H + 1) (α i)) ∧
      ∑ i, μ i = k ∧ (∀ i, 0 < μ i) ∧ (∀ i, ∃ j, α j = τ (α i) ∧ μ j = μ i) ∧ D ≠ 0 ∧
      IsIntegralWithHouseBound (polyCoeffBound k H) D ∧ (∀ i, (P i).natDegree < μ i) ∧
      (∀ i j, IsIntegralWithHouseBound (polyCoeffBound k H) ((P i).coeff j)) ∧
      ∀ m, D * (u m : K) = exponentialPolynomialValue α P m := by
  classical
  obtain ⟨step, nonzeroConstant, boundedCoefficients, boundedInitialValues⟩ := recurrence
  obtain ⟨monic, orderDegree⟩ := characteristicPolynomialMonicAndDegree a
  set f := recurrenceCharPoly2 a with f_def

  -- Lines 71–105. Choose a splitting field already embedded in ℂ and
  -- restrict conjugation; its generators are roots of the rational polynomial.
  have splitsInComplex : (f.map (algebraMap ℚ ℂ)).Splits := IsAlgClosed.splits _
  let M : IntermediateField ℚ ℂ := IntermediateField.adjoin ℚ (f.rootSet ℂ)
  have : IsSplittingField ℚ M f := IntermediateField.adjoin_rootSet_isSplittingField splitsInComplex
  have : FiniteDimensional ℚ M := IsSplittingField.finiteDimensional M f
  have : NumberField M := NumberField.mk
  have fieldDegree : Module.finrank ℚ M ≤ k.factorial := by
    rw [← orderDegree]
    exact splittingDegreeAtMostFactorial f M
  let conjAlgHom : ℂ →ₐ[ℚ] ℂ := (starRingEnd ℂ).toRatAlgHom
  have fieldClosedUnderConjugation (x : ℂ) (hx : x ∈ M) : starRingEnd ℂ x ∈ M := by
    have mappedGeneratorsInField : M.map conjAlgHom ≤ M := by
      change (IntermediateField.adjoin ℚ (f.rootSet ℂ)).map conjAlgHom ≤ _
      rw [IntermediateField.adjoin_map, IntermediateField.adjoin_le_iff]
      rintro _ ⟨z, root, rfl⟩
      apply IntermediateField.subset_adjoin
      rw [mem_rootSet] at root ⊢
      refine ⟨root.1, ?_⟩
      rw [Polynomial.aeval_algHom_apply, root.2, map_zero]
    exact mappedGeneratorsInField ⟨x, hx, rfl⟩
  let σ : M →+* ℂ := (IntermediateField.val M).toRingHom
  let τ : M →+* M := ((starRingEnd ℂ).comp σ).codRestrict M
    (fun x => fieldClosedUnderConjugation x x.2)
  have conjugationCommutes (x : M) : σ (τ x) = starRingEnd ℂ (σ x) := rfl

  -- Lines 106–132. Enumerate the distinct roots by Fin and recover
  -- multiplicities by counting occurrences in the root multiset.
  set g := f.map (algebraMap ℚ M) with g_def
  have splitsInField : g.Splits := IsSplittingField.splits M f
  have gDegree : g.natDegree = k := by rw [g_def, natDegree_map, orderDegree]
  have rootsCardinality : Multiset.card g.roots = k := by
    rw [← splitsInField.natDegree_eq_card_roots, gDegree]
  have nonzeroPolynomial : g ≠ 0 := (monic.map (algebraMap ℚ M)).ne_zero
  have reverseMap : (reverseStateCharacteristicPolynomial k fun i => a (Fin.rev i)).map
      (Int.castRingHom M) = g := reversedCharacteristicPolynomialMap a M
  have reverseEvaluation (x : M) :
      aeval x (reverseStateCharacteristicPolynomial k fun i => a (Fin.rev i)) = g.eval x := by
    rw [← reverseMap]
    exact (eval_map_algebraMap _ _).symm
  let roots := g.roots.toFinset
  let enumerate := roots.equivFin.symm
  let α (i : Fin roots.card) : M := enumerate i
  have distinct : Function.Injective α := Subtype.val_injective.comp enumerate.injective
  have isRoot (i : Fin roots.card) : g.eval (α i) = 0 :=
    (mem_roots nonzeroPolynomial).mp (Multiset.mem_toFinset.mp (enumerate i).2)
  have nonzeroRoot (i : Fin roots.card) : α i ≠ 0 := by
    intro rootIsZero
    have evaluation := isRoot i
    rw [rootIsZero, ← coeff_zero_eq_eval_zero, g_def, coeff_map] at evaluation
    exact nonzeroConstant ((map_eq_zero_iff _ (algebraMap ℚ M).injective).mp evaluation)
  have boundedRoots (i : Fin roots.card) : IsIntegralWithHouseBound (H + 1) (α i) :=
    recurrence_root_integral_bounded M k H (fun j => a (Fin.rev j))
      (fun j => boundedCoefficients (Fin.rev j)) (α i) (by
        rw [reverseEvaluation]
        exact isRoot i)
  let μ (i : Fin roots.card) := g.roots.count (α i)
  have totalMultiplicity : ∑ i, μ i = k := by
    rw [← rootsCardinality, ← Multiset.toFinset_sum_count_eq,
      ← Finset.sum_coe_sort roots (fun b => g.roots.count b)]
    exact Equiv.sum_comp enumerate (fun b : roots => g.roots.count (b : M))
  have positiveMultiplicity (i : Fin roots.card) : 0 < μ i :=
    Multiset.count_pos.mpr (Multiset.mem_toFinset.mp (enumerate i).2)

  -- Lines 133–138. Interpolation matches the first k terms of D * u.
  -- If an interpolating polynomial is zero, use μ i > 0 to bound its natDegree.
  obtain ⟨D, P, denominatorNe, boundedDenominator, degreeBound, boundedPolynomials, matchesInitial⟩ :=
    interpolation_bound_of_uniqueness initialZerosForceAllCoefficientsZero M k H _ α μ (fun i : Fin k => u i)
      distinct nonzeroRoot boundedRoots totalMultiplicity (fun i => boundedInitialValues i i.2)
  have natDegreeBound (i : Fin roots.card) : (P i).natDegree < μ i := by
    by_cases zero : P i = 0
    · simp [zero, positiveMultiplicity i]
    · exact (natDegree_lt_iff_degree_lt zero).mpr (degreeBound i)

  -- Lines 139–165. Both sequences solve the reverse-state recurrence.
  -- On the interpolation side, use divisibility by (X - α i) ^ μ i
  -- to show that each polynomial-exponential basis term satisfies it.
  have scaledRecurrence : SatisfiesReverseStateRecurrence k (fun i => a (Fin.rev i))
      (fun m => D * (u m : M)) := by
    intro m
    have castStep := integerRecurrenceCastToReverseState step M m
    simp only at castStep ⊢
    rw [castStep, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  let basisTerm (i : Fin roots.card) (j m : ℕ) := (m : M) ^ j * α i ^ m
  have basisRecurrence (i : Fin roots.card) (j : ℕ) (degree : j < μ i) :
      SatisfiesReverseStateRecurrence k (fun p => a (Fin.rev p)) (basisTerm i j) := by
    have factorDivides : (X - C (α i)) ^ μ i ∣
        (reverseStateCharacteristicPolynomial k fun p => a (Fin.rev p)).map (Int.castRingHom M) := by
      rw [reverseMap]
      simp only [μ]
      rw [count_roots]
      exact pow_rootMultiplicity_dvd _ _
    exact polyExpSeq_satisfies_recurrence M k (fun p => a (Fin.rev p)) (α i) (μ i)
      (nonzeroRoot i) factorDivides j degree
  have expansionAsBasisSum (m : ℕ) : exponentialPolynomialValue α P m =
      ∑ i, ∑ j ∈ Finset.range (μ i), (P i).coeff j * basisTerm i j m := by
    unfold exponentialPolynomialValue
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [eval_eq_sum_range' (natDegreeBound i), Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    unfold basisTerm
    ring
  have expansionRecurrence : SatisfiesReverseStateRecurrence k (fun i => a (Fin.rev i))
      (exponentialPolynomialValue α P) := by
    intro m
    simp only [expansionAsBasisSum, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j hj => ?_
    have basisStep := basisRecurrence i j (Finset.mem_range.mp hj) m
    simp only at basisStep
    rw [basisStep, Finset.mul_sum]
    exact Finset.sum_congr rfl fun p _ => by ring
  have matchesEverywhere := rec_seq_initial_recurrence_unique.2 M k (fun i => a (Fin.rev i))
    _ _ scaledRecurrence expansionRecurrence (fun m hm => matchesInitial ⟨m, hm⟩)

  -- Lines 166–184. Coefficients of g come from ℚ, so τ fixes the polynomial,
  -- and therefore preserves the full multiset of roots, not just its support.
  have fixedPolynomial : g.map τ = g := by
    rw [g_def, Polynomial.map_map]
    congr 1
    exact RingHom.ext_rat _ _
  have conjugateIsRoot (x : M) (root : g.eval x = 0) : g.eval (τ x) = 0 := by
    rw [← fixedPolynomial, eval_map, eval₂_hom, root, map_zero]
  have fixedRootMultiset : g.roots.map τ = g.roots := by
    rw [roots_map_of_injective_of_card_eq_natDegree τ.injective
      (by rw [rootsCardinality, gDegree]), fixedPolynomial]
  have conjugateMultiplicity (x : M) : g.roots.count (τ x) = g.roots.count x := by
    calc
      g.roots.count (τ x) = (g.roots.map τ).count (τ x) := by rw [fixedRootMultiset]
      _ = g.roots.count x := Multiset.count_map_eq_count' _ _ τ.injective x
  have pairedRoots (i : Fin roots.card) : ∃ j, α j = τ (α i) ∧ μ j = μ i := by
    have member : τ (α i) ∈ roots :=
      Multiset.mem_toFinset.mpr ((mem_roots nonzeroPolynomial).mpr (conjugateIsRoot _ (isRoot i)))
    let partner := enumerate.symm ⟨τ (α i), member⟩
    have partnerRoot : α partner = τ (α i) := by
      simp only [α, partner, Equiv.apply_symm_apply]
    refine ⟨partner, partnerRoot, ?_⟩
    unfold μ
    rw [partnerRoot, conjugateMultiplicity]
  exact ⟨M, inferInstance, inferInstance, σ, τ, roots.card, α, μ, D, P, fieldDegree,
    conjugationCommutes, distinct, nonzeroRoot, boundedRoots, totalMultiplicity,
    positiveMultiplicity, pairedRoots, denominatorNe, boundedDenominator, natDegreeBound,
    boundedPolynomials, fun m => congrFun matchesEverywhere m⟩

-- Project 03 · P.M59894 · lines 187–189 · adapted
theorem enlargeHouseBound {K : Type*} [Field K] {R R' : ℝ} {x : K} (leBound : R ≤ R')
    (bounded : IsIntegralWithHouseBound R x) : IsIntegralWithHouseBound R' x :=
  ⟨bounded.1, fun σ => (bounded.2 σ).trans leBound⟩

-- Project 03 · P.M59894 · lines 191–197 · adapted
/-- An embedding maps the bases and the coefficients, leaving the natural
argument of the exponential polynomial unchanged. -/
theorem mapExponentialPolynomialValue {F E : Type*} [Field F] [Field E] (φ : F →+* E)
    {n : ℕ} (α : Fin n → F) (P : Fin n → F[X]) (m : ℕ) :
    φ (exponentialPolynomialValue α P m) =
      exponentialPolynomialValue (fun i => φ (α i)) (fun i => (P i).map φ) m := by
  unfold exponentialPolynomialValue
  rw [map_sum]
  refine Finset.sum_congr rfl ?_
  intro i _
  rw [map_mul, map_pow, eval_map, ← map_natCast φ m, eval₂_hom]

-- Project 03 · P.M59894 · lines 199–200
def algebraicClassDataBound (k H : ℕ) : ℕ :=
  polyCoeffBound k H + (H + 1) ^ skolemResiduePeriod k + zeroThreshold k H

-- Project 03 · P.M59894 · lines 202–239 · adapted
theorem algebraicClassDataBoundSpecification : AlgebraicDataBoundWith algebraicClassDataBound := by
  intro k H a u recurrence
  obtain ⟨K, _, _, σ, τ, n, α, μ, D, P, fieldDegree, conjugationCommutes, distinct, nonzeroRoot,
      boundedRoots, totalMultiplicity, positiveMultiplicity, -, denominatorNe, denominatorHouse,
      degreeBound, coefficientHouse, expansion⟩ := existsNumberFieldExpansion recurrence
  refine ⟨K, inferInstance, inferInstance, σ, τ, fieldDegree, conjugationCommutes, ?_⟩
  intro r residue

  -- Lines 207–216. A positive multiplicity at each root bounds the number
  -- of distinct roots by the order. The period is divisible by all
  -- torsion orders in K, so grouping powers makes the new bases nondegenerate.
  have positivePeriod : 0 < skolemResiduePeriod k := Nat.factorial_pos _
  have multiplicityLeOrder (i : Fin n) : μ i ≤ k :=
    totalMultiplicity ▸ Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  have rootCountLeOrder : n ≤ k := by
    calc
      n = ∑ _i : Fin n, 1 := by simp
      _ ≤ ∑ i, μ i := Finset.sum_le_sum fun i _ => positiveMultiplicity i
      _ = k := totalMultiplicity
  obtain ⟨s, β, Q, -, nondegenerate, nonzeroPolynomial, -, poweredRootHouse,
      groupedCoefficientHouse, progression⟩ := exp_poly_progression_bound K k H
    (skolemResiduePeriod k) (polyCoeffBound k H) n α P rootCountLeOrder distinct nonzeroRoot
    boundedRoots (fun i => (degreeBound i).trans_le (multiplicityLeOrder i))
    coefficientHouse positivePeriod (fun ζ torsion => rootOfUnityKilledBySkolemPeriod fieldDegree torsion)
    r residue

  -- Lines 217–224. All three size estimates are bounded by their sum.
  have denominatorBudget : (polyCoeffBound k H : ℝ) ≤ algebraicClassDataBound k H := by
    unfold algebraicClassDataBound
    exact_mod_cast (Nat.le_add_right _ _).trans (Nat.le_add_right _ _)
  have poweredRootBudget : (((H + 1) ^ skolemResiduePeriod k : ℕ) : ℝ) ≤
      algebraicClassDataBound k H := by
    unfold algebraicClassDataBound
    exact_mod_cast (Nat.le_add_left _ _).trans (Nat.le_add_right _ _)
  have coefficientBudget : (zeroSetConst k H (skolemResiduePeriod k) (polyCoeffBound k H) : ℝ) ≤
      algebraicClassDataBound k H := by
    unfold algebraicClassDataBound
    exact_mod_cast Nat.le_add_left _ _
  have embeddedDenominatorNe : σ D ≠ 0 := (map_ne_zero σ).mpr denominatorNe

  -- Lines 225–239. Transport the class form to ℂ and absorb D⁻¹ into each
  -- polynomial. Distinctness follows from nondegeneracy at exponent one.
  let complexBase (i : Fin s) := σ (β i)
  let complexPolynomial (i : Fin s) := C (σ D)⁻¹ * (Q i).map σ
  have distinctComplexBases : Function.Injective complexBase := by
    intro i j sameBase
    by_contra different
    have equalInField : β i = β j := σ.injective sameBase
    apply nondegenerate.2 i j different 1 one_pos
    rw [equalInField, pow_one, div_self (nondegenerate.1 j)]
  have nonzeroComplexPolynomial (i : Fin s) : complexPolynomial i ≠ 0 :=
    mul_ne_zero (C_ne_zero.mpr (inv_ne_zero embeddedDenominatorNe))
      ((Polynomial.map_ne_zero_iff σ.injective).mpr (nonzeroPolynomial i))
  have complexExpansion (m : ℕ) :
      (u (skolemResiduePeriod k * m + r) : ℂ) =
        exponentialPolynomialValue complexBase complexPolynomial m := by
    have embedded := congrArg σ ((expansion (skolemResiduePeriod k * m + r)).trans (progression m))
    rw [map_mul, map_intCast, mapExponentialPolynomialValue] at embedded
    unfold exponentialPolynomialValue at embedded ⊢
    simp only [complexBase, complexPolynomial, eval_mul, eval_C, mul_assoc, ← Finset.mul_sum]
    rw [← embedded, ← mul_assoc, inv_mul_cancel₀ embeddedDenominatorNe, one_mul]
  exact ⟨s, β, Q, D, denominatorNe, enlargeHouseBound denominatorBudget denominatorHouse,
    fun i => enlargeHouseBound poweredRootBudget (poweredRootHouse i),
    fun i j => enlargeHouseBound coefficientBudget (groupedCoefficientHouse i j),
    distinctComplexBases, fun i => (map_ne_zero σ).mpr (nondegenerate.1 i),
    nonzeroComplexPolynomial, complexExpansion⟩

-- Project 03 · P.M59894 · lines 241–246 · adapted
theorem naturalPowerPrimitiveRecursive : Primrec₂ ((· ^ ·) : ℕ → ℕ → ℕ) := by
  -- Iterate multiplication by the fixed base, starting at one.
  refine (Primrec.nat_rec (f := fun _ : ℕ => 1) (g := fun a p => p.2 * a) (Primrec.const 1)
    (Primrec.nat_mul.comp (Primrec.snd.comp Primrec.snd) Primrec.fst)).of_eq fun a b => ?_
  induction b with
  | zero => rfl
  | succ b ih => simp only [ih, pow_succ]

-- Project 03 · P.M59894 · lines 248–255 · adapted
theorem factorialPrimitiveRecursive : Primrec Nat.factorial := by
  -- Start at one and multiply by the successor of the current index.
  refine (Primrec.nat_rec' (f := id) (g := fun _ : ℕ => 1) (h := fun _ p => (p.1 + 1) * p.2)
    Primrec.id (Primrec.const 1)
    (Primrec.nat_mul.comp (Primrec.nat_add.comp (Primrec.fst.comp Primrec.snd) (Primrec.const 1))
      (Primrec.snd.comp Primrec.snd))).of_eq fun n => ?_
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [id, Nat.factorial_succ] at ih ⊢
    rw [ih]

-- Project 03 · P.M59894 · lines 257–277 · adapted
theorem computableAlgebraicClassDataBound : Computable₂ algebraicClassDataBound := by
  have computableAdd {f g : ℕ × ℕ → ℕ} (hf : Computable f) (hg : Computable g) :
      Computable fun p => f p + g p := Primrec.nat_add.to_comp.comp hf hg
  have computableMul {f g : ℕ × ℕ → ℕ} (hf : Computable f) (hg : Computable g) :
      Computable fun p => f p * g p := Primrec.nat_mul.to_comp.comp hf hg
  have computablePow {f g : ℕ × ℕ → ℕ} (hf : Computable f) (hg : Computable g) :
      Computable fun p => f p ^ g p := naturalPowerPrimitiveRecursive.to_comp.comp hf hg
  have order : Computable fun p : ℕ × ℕ => p.1 := Computable.fst
  have height : Computable fun p : ℕ × ℕ => p.2 := Computable.snd
  have period : Computable fun p : ℕ × ℕ => skolemResiduePeriod p.1 :=
    (computable_skolem_period_and_bounds (fun _ _ _ => 0) (fun _ _ => 0) (Computable.const 0)
      (Computable.const 0)).1.comp order
  have heightPlusOne := computableAdd height (.const 1)
  have denominatorBudget : Computable fun p : ℕ × ℕ => polyCoeffBound p.1 p.2 := by
    unfold polyCoeffBound
    exact computableMul (factorialPrimitiveRecursive.to_comp.comp order)
      (computablePow (computableMul (computablePow order order) (computablePow heightPlusOne order)) order)
  have poweredRootBudget := computablePow heightPlusOne period
  have groupedCoefficientBudget : Computable fun p : ℕ × ℕ => zeroThreshold p.1 p.2 := by
    unfold zeroThreshold zeroSetConst
    have rootsSquared := computablePow order (.const 2)
    have progressionFactors := computablePow (computableMul (.const 2) period) order
    exact computableMul (computableMul (computableMul rootsSquared poweredRootBudget)
      progressionFactors) denominatorBudget
  exact computableAdd (computableAdd denominatorBudget poweredRootBudget) groupedCoefficientBudget

-- Project 03 · P.M59894 · lines 279–280 · adapted
theorem effectiveAlgebraicClassDataBound : AlgebraicDataBoundEffective :=
  ⟨algebraicClassDataBound, computableAlgebraicClassDataBound, algebraicClassDataBoundSpecification⟩

end SkolemPositivityTeaching
