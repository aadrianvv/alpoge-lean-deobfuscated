import SkolemPositivity.CoefficientIndependence
import SkolemPositivity.EffectiveAlgebraicData

/-!
# Grouping characteristic roots on a residue class

On substituting `L*m + r`, a term `Rᵢ(m) γᵢ^m` becomes
`[γᵢ^r Rᵢ(L*m + r)] (γᵢ^L)^m`. Two different roots can now have the
same base. Add the bracketed polynomials for each base **before** removing
zero polynomials. For example, on odd indices the two terms in `1 + (-1)^m`
cancel, leaving the empty sum.

A root of multiplicity `μᵢ` contributes a polynomial of degree below `μᵢ`.
Affine substitution cannot increase this degree. A sum of polynomials has
degree at most the largest of their degrees, so one group uses at most the
sum of its multiplicities. This bounds the size of the constructed form;
transferring the bound to *every* form is a separate uniqueness argument.

Source · project-03 · P.M35734, Alpöge–Anonymous–Claude. This adaptation
keeps all three theorem types. It presents the grouping argument first,
then obtains its input from the number-field expansion in P.M59894.
The reversible draft is `Edition/P/Roth/C/ClassFormDecompositionProof.lean`.
-/

noncomputable section

namespace SkolemPositivityTeaching

open ArithmeticCore.Roth2.Positivity2 ArithmeticCore.Roth2.Subspace2 Polynomial

-- Project 03 · P.M35734 · lines 78–194 · adapted
/-- Restrict a root expansion to a progression of any positive step that kills
all torsion ratios. The offset need not be smaller than the step. -/
theorem classFormOfRootExpansion {u : ℕ → ℤ} {n k L : ℕ} {γ : Fin n → ℂ}
    {μ : Fin n → ℕ} {R : Fin n → ℂ[X]} (π : Equiv.Perm (Fin n))
    (_distinctRoots : Function.Injective γ) (nonzeroRoot : ∀ i, γ i ≠ 0)
    (totalMultiplicity : ∑ i, μ i = k) (degreeBound : ∀ i, (R i).natDegree < μ i)
    (expansion : ∀ m, (u m : ℂ) = exponentialPolynomialValue γ R m)
    (conjugates : ∀ i, γ (π i) = starRingEnd ℂ (γ i) ∧ R (π i) = (R i).map (starRingEnd ℂ))
    (positiveStep : 0 < L)
    (killsTorsion : ∀ i j, (∃ M : ℕ, 0 < M ∧ (γ i / γ j) ^ M = 1) → (γ i / γ j) ^ L = 1)
    (r : ℕ) :
    ∃ (s : ℕ) (β : Fin s → ℂ) (Q : Fin s → ℂ[X]),
      ResidueClassExponentialForm u L r β Q ∧
      ∑ i, ((Q i).natDegree + 1) ≤ k ∧ hasNondegenerateBases β ∧
      ∀ i, ∃ j, β j = starRingEnd ℂ (β i) ∧ Q j = (Q i).map (starRingEnd ℂ) := by
  classical
  -- Lines 88–98. The fiber of b contains all roots that become b on taking Lth powers.
  let affine : ℂ[X] := C (L : ℂ) * X + C (r : ℂ)
  let shifted (i : Fin n) := C (γ i ^ r) * (R i).comp affine
  let fiber (b : ℂ) := Finset.univ.filter fun i => γ i ^ L = b
  let grouped (b : ℂ) := ∑ i ∈ fiber b, shifted i
  let powers := Finset.univ.image fun i => γ i ^ L
  let surviving := powers.filter fun b => grouped b ≠ 0
  have powerInImage : ∀ i ∈ (Finset.univ : Finset (Fin n)), γ i ^ L ∈ powers :=
    fun i hi => Finset.mem_image_of_mem _ hi
  have nonzeroGroup (b : ℂ) (hb : b ∈ surviving) : grouped b ≠ 0 :=
    (Finset.mem_filter.mp hb).2
  have representative (b : ℂ) (hb : b ∈ surviving) : ∃ i, γ i ^ L = b := by
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hb).1
    exact ⟨i, hi⟩

  -- Lines 99–122. Evaluate on the progression, factor b^m out of each fiber,
  -- then omit fibers whose entire polynomial vanishes.
  have groupedExpansion (m : ℕ) :
      (u (L * m + r) : ℂ) = ∑ b ∈ surviving, (grouped b).eval (m : ℂ) * b ^ m := by
    have restrictTerm (i : Fin n) :
        (R i).eval ((L * m + r : ℕ) : ℂ) * γ i ^ (L * m + r) =
          (shifted i).eval (m : ℂ) * (γ i ^ L) ^ m := by
      have affineValue : affine.eval (m : ℂ) = ((L * m + r : ℕ) : ℂ) := by
        simp only [affine, eval_add, eval_mul, eval_C, eval_X, Nat.cast_add, Nat.cast_mul]
      unfold shifted
      rw [eval_mul, eval_C, eval_comp, affineValue, pow_add, pow_mul]
      ring
    have factorFiber (b : ℂ) :
        ∑ i ∈ fiber b, (shifted i).eval (m : ℂ) * (γ i ^ L) ^ m =
          (grouped b).eval (m : ℂ) * b ^ m := by
      unfold grouped
      rw [eval_finsetSum, Finset.sum_mul]
      refine Finset.sum_congr rfl ?_
      intro i hi
      rw [(Finset.mem_filter.mp hi).2]
    calc
      (u (L * m + r) : ℂ) = ∑ i, (shifted i).eval (m : ℂ) * (γ i ^ L) ^ m := by
        rw [expansion]
        unfold exponentialPolynomialValue
        exact Finset.sum_congr rfl fun i _ => restrictTerm i
      _ = ∑ b ∈ powers, (grouped b).eval (m : ℂ) * b ^ m := by
        rw [← Finset.sum_fiberwise_of_maps_to powerInImage]
        exact Finset.sum_congr rfl fun b _ => factorFiber b
      _ = ∑ b ∈ surviving, (grouped b).eval (m : ℂ) * b ^ m := by
        unfold surviving
        refine (Finset.sum_filter_of_ne fun b _ nonzeroValue => ?_).symm
        intro zeroPolynomial
        apply nonzeroValue
        rw [zeroPolynomial, eval_zero, zero_mul]

  -- Lines 123–141. Each coefficient still has degree below its own root multiplicity.
  have shiftedDegree (i : Fin n) : (shifted i).natDegree < μ i := by
    have affineDegree : affine.natDegree ≤ 1 := natDegree_linear_le
    calc
      (shifted i).natDegree ≤ ((R i).comp affine).natDegree := natDegree_C_mul_le _ _
      _ ≤ (R i).natDegree * affine.natDegree := natDegree_comp_le
      _ ≤ (R i).natDegree * 1 := Nat.mul_le_mul_left _ affineDegree
      _ = (R i).natDegree := mul_one _
      _ < μ i := degreeBound i
  have groupSize (b : ℂ) (hb : b ∈ surviving) :
      (grouped b).natDegree + 1 ≤ ∑ i ∈ fiber b, μ i := by
    let multiplicity := ∑ i ∈ fiber b, μ i
    have covered (i : Fin n) (hi : i ∈ fiber b) : μ i ≤ multiplicity :=
      Finset.single_le_sum (fun _ _ => Nat.zero_le _) hi
    -- Natural subtraction truncates at zero. A representative ensures we
    -- really can subtract one from this fiber's multiplicity and add it back.
    have positive : 0 < multiplicity := by
      obtain ⟨i, hi⟩ := representative b hb
      have member : i ∈ fiber b := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩
      exact (Nat.zero_le _).trans_lt ((degreeBound i).trans_le (covered i member))
    have groupedDegree : (grouped b).natDegree ≤ multiplicity - 1 := by
      unfold grouped
      refine natDegree_sum_le_of_forall_le _ _ fun i hi => ?_
      exact Nat.le_sub_one_of_lt ((shiftedDegree i).trans_le (covered i hi))
    exact (Nat.le_sub_one_iff_lt positive).mp groupedDegree

  -- Lines 142–158. Conjugation permutes the fibers because L and r are real.
  have conjugateGroup (b : ℂ) :
      grouped (starRingEnd ℂ b) = (grouped b).map (starRingEnd ℂ) := by
    have affineFixed : affine.map (starRingEnd ℂ) = affine := by
      simp only [affine, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C,
        Polynomial.map_X, map_natCast, Polynomial.map_natCast]
    unfold grouped
    rw [Polynomial.map_sum]
    symm
    refine Finset.sum_equiv π (fun i => ?_) (fun i _ => ?_)
    · unfold fiber
      rw [Finset.mem_filter, Finset.mem_filter, (conjugates i).1, ← map_pow]
      simp only [Finset.mem_univ, true_and]
      exact ((starRingEnd ℂ).injective.eq_iff).symm
    · unfold shifted
      rw [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_comp, affineFixed,
        (conjugates i).1, (conjugates i).2, map_pow]

  -- Lines 159–169. Enumerating a set rather than a list gives distinct bases,
  -- even if several original roots landed in the same fiber.
  let enumerate := surviving.equivFin.symm
  let β (t : Fin surviving.card) : ℂ := enumerate t
  let Q (t : Fin surviving.card) := grouped (β t)
  have survives (t : Fin surviving.card) : β t ∈ surviving := (enumerate t).2
  have distinct : Function.Injective β := fun _ _ h => enumerate.injective (Subtype.ext h)
  have nonzeroBase (t : Fin surviving.card) : β t ≠ 0 := by
    obtain ⟨i, hi⟩ := representative _ (survives t)
    rw [← hi]
    exact pow_ne_zero _ (nonzeroRoot i)
  have classForm : ResidueClassExponentialForm u L r β Q := by
    refine ⟨distinct, nonzeroBase, fun t => nonzeroGroup _ (survives t), ?_⟩
    intro m
    rw [groupedExpansion m]
    unfold exponentialPolynomialValue
    exact (Finset.sum_coe_sort surviving fun b => (grouped b).eval (m : ℂ) * b ^ m).symm.trans
      (Equiv.sum_comp enumerate
        (fun b : surviving => (grouped b).eval (m : ℂ) * (b : ℂ) ^ m)).symm

  -- Lines 170–177. Restore the discarded fibers in an upper bound. Summing
  -- over the full image counts each original root's multiplicity exactly once.
  have totalSize : ∑ t, ((Q t).natDegree + 1) ≤ k := by
    calc
      ∑ t, ((Q t).natDegree + 1) = ∑ b ∈ surviving, ((grouped b).natDegree + 1) :=
        (Equiv.sum_comp enumerate (fun b : surviving => (grouped b).natDegree + 1)).trans
          (Finset.sum_coe_sort surviving fun b => (grouped b).natDegree + 1)
      _ ≤ ∑ b ∈ surviving, ∑ i ∈ fiber b, μ i := Finset.sum_le_sum groupSize
      _ ≤ ∑ b ∈ powers, ∑ i ∈ fiber b, μ i :=
        Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
      _ = ∑ i, μ i := by
        unfold fiber
        rw [Finset.sum_fiberwise_of_maps_to powerInImage]
      _ = k := totalMultiplicity

  -- Lines 178–185. A torsion ratio of new bases lifts to a torsion ratio
  -- of old roots. The choice of L then puts those roots in the same fiber.
  have nondegenerate : hasNondegenerateBases β := by
    refine ⟨nonzeroBase, ?_⟩
    intro t t' different M positiveM torsion
    obtain ⟨i, hi⟩ := representative _ (survives t)
    obtain ⟨j, hj⟩ := representative _ (survives t')
    have lifted : (γ i / γ j) ^ (L * M) = 1 := by
      rw [pow_mul, div_pow, hi, hj, torsion]
    have samePower := killsTorsion i j ⟨L * M, Nat.mul_pos positiveStep positiveM, lifted⟩
    rw [div_pow, div_eq_one_iff_eq (pow_ne_zero _ (nonzeroRoot j)), hi, hj] at samePower
    exact different (distinct samePower)

  -- Lines 186–194. The conjugate polynomial is nonzero, so its base was
  -- not discarded. The inverse enumeration gives its index in the class form.
  have paired (t : Fin surviving.card) :
      ∃ j, β j = starRingEnd ℂ (β t) ∧ Q j = (Q t).map (starRingEnd ℂ) := by
    obtain ⟨i, hi⟩ := representative _ (survives t)
    have conjugateSurvives : starRingEnd ℂ (β t) ∈ surviving := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨π i, Finset.mem_univ _, ?_⟩, ?_⟩
      · rw [(conjugates i).1, ← map_pow, hi]
      · rw [conjugateGroup]
        exact (Polynomial.map_ne_zero_iff (starRingEnd ℂ).injective).mpr
          (nonzeroGroup _ (survives t))
    let partner := enumerate.symm ⟨_, conjugateSurvives⟩
    have partnerBase : β partner = starRingEnd ℂ (β t) := by
      simp only [β, partner, Equiv.apply_symm_apply]
    refine ⟨partner, partnerBase, ?_⟩
    unfold Q
    rw [partnerBase, conjugateGroup]
  exact ⟨surviving.card, β, Q, classForm, totalSize, nondegenerate, paired⟩

-- Project 03 · P.M35734 · lines 9–75 · adapted
/-- The number field gives conjugate roots of equal multiplicity. For the
coefficient polynomials the corresponding symmetry follows from uniqueness,
since conjugating the integer sequence leaves all of its values unchanged. -/
theorem existsConjugationStableExpansion {k H : ℕ} {a : Fin k → ℤ} {u : ℕ → ℤ}
    (recurrence : BoundedRecurrenceData k H a u) :
    ∃ (n : ℕ) (γ : Fin n → ℂ) (μ : Fin n → ℕ) (R : Fin n → ℂ[X]) (π : Equiv.Perm (Fin n)),
      Function.Injective γ ∧ (∀ i, γ i ≠ 0) ∧ ∑ i, μ i = k ∧ (∀ i, (R i).natDegree < μ i) ∧
      (∀ m, (u m : ℂ) = exponentialPolynomialValue γ R m) ∧
      (∀ i, γ (π i) = starRingEnd ℂ (γ i) ∧ R (π i) = (R i).map (starRingEnd ℂ)) ∧
      ∀ i j, (∃ M : ℕ, 0 < M ∧ (γ i / γ j) ^ M = 1) →
        (γ i / γ j) ^ skolemResiduePeriod k = 1 := by
  classical
  -- Lines 17–33. The expansion over K represents D * u. Embed into ℂ and
  -- divide each coefficient polynomial by the same nonzero denominator.
  obtain ⟨K, _, _, σ, τ, n, α, μ, D, P, fieldDegree, embedsConjugation, distinct,
      nonzero, -, totalMultiplicity, -, rootPartners, denominatorNe, -, degreeBound, -,
      scaledExpansion⟩ := existsNumberFieldExpansion recurrence
  let γ (i : Fin n) := σ (α i)
  let R (i : Fin n) := C (σ D)⁻¹ * (P i).map σ
  have distinctRoots : Function.Injective γ := σ.injective.comp distinct
  have nonzeroRoot (i : Fin n) : γ i ≠ 0 := (map_ne_zero σ).mpr (nonzero i)
  have complexDegree (i : Fin n) : (R i).natDegree < μ i :=
    (natDegree_C_mul_le _ _).trans_lt (natDegree_map_le.trans_lt (degreeBound i))
  have expansion (m : ℕ) : (u m : ℂ) = exponentialPolynomialValue γ R m := by
    have denominatorImageNe : σ D ≠ 0 := (map_ne_zero σ).mpr denominatorNe
    have embedded := congrArg σ (scaledExpansion m)
    rw [map_mul, map_intCast, mapExponentialPolynomialValue] at embedded
    unfold exponentialPolynomialValue at embedded ⊢
    simp only [γ, R, eval_mul, eval_C, mul_assoc, ← Finset.mul_sum]
    rw [← embedded, ← mul_assoc, inv_mul_cancel₀ denominatorImageNe, one_mul]

  -- Lines 34–42. Two applications of τ give the original root. Injectivity
  -- upgrades the choice of a conjugate index to an involutive permutation.
  choose partner partnerRoot partnerMultiplicity using rootPartners
  have conjugateTwice (x : K) : τ (τ x) = x := by
    apply σ.injective
    rw [embedsConjugation, embedsConjugation]
    simp
  have partnerTwice : Function.Involutive partner := by
    intro i
    apply distinct
    rw [partnerRoot, partnerRoot, conjugateTwice]
  let π := Function.Involutive.toPerm partner partnerTwice
  have permTwice (i : Fin n) : π (π i) = i := partnerTwice i
  have conjugateRoot (i : Fin n) : γ (π i) = starRingEnd ℂ (γ i) := by
    change σ (α (partner i)) = starRingEnd ℂ (σ (α i))
    rw [partnerRoot, embedsConjugation]

  -- Lines 43–50. Conjugate the identity, then reindex to express both
  -- expansions on the very same ordered family of complex roots γ.
  have conjugateExpansion (m : ℕ) :
      (u m : ℂ) = exponentialPolynomialValue γ (fun i => (R (π i)).map (starRingEnd ℂ)) m := by
    have conjugated := congrArg (starRingEnd ℂ) (expansion m)
    rw [map_intCast, mapExponentialPolynomialValue] at conjugated
    rw [conjugated]
    unfold exponentialPolynomialValue
    refine Fintype.sum_equiv π _ _ fun i => ?_
    simp only [permTwice, conjugateRoot]

  -- Lines 51–71. Both polynomials at i have degree below μ i. Their difference
  -- has the same bound, so the first k zero values force it to vanish identically.
  let difference (i : Fin n) := R i - (R (π i)).map (starRingEnd ℂ)
  have differenceSize : ∑ i, ((difference i).natDegree + 1) ≤ k := by
    rw [← totalMultiplicity]
    refine Finset.sum_le_sum ?_
    intro i _
    have sameMultiplicity : μ (π i) = μ i := partnerMultiplicity i
    have conjugateDegree : ((R (π i)).map (starRingEnd ℂ)).natDegree < μ i :=
      natDegree_map_le.trans_lt ((complexDegree (π i)).trans_eq sameMultiplicity)
    have belowMultiplicity : (difference i).natDegree < μ i :=
      (natDegree_sub_le _ _).trans_lt (max_lt_iff.mpr ⟨complexDegree i, conjugateDegree⟩)
    exact Nat.succ_le_of_lt belowMultiplicity
  have initialZeros (m : ℕ) (_ : m < k) : exponentialPolynomialValue γ difference m = 0 := by
    have original := expansion m
    have conjugated := conjugateExpansion m
    unfold exponentialPolynomialValue at original conjugated ⊢
    simp only [difference, eval_sub, sub_mul, Finset.sum_sub_distrib]
    rw [← original, ← conjugated, sub_self]
  have differenceZero := initialZerosForceAllCoefficientsZero ℂ k n γ difference
    distinctRoots nonzeroRoot differenceSize initialZeros
  have conjugatePolynomial (i : Fin n) : R (π i) = (R i).map (starRingEnd ℂ) := by
    have zero := differenceZero (π i)
    simp only [difference, permTwice] at zero
    exact sub_eq_zero.mp zero

  -- Lines 72–75. Detect torsion back in K, apply its degree bound there,
  -- and transport the common exponent to ℂ.
  refine ⟨n, γ, μ, R, π, distinctRoots, nonzeroRoot, totalMultiplicity, complexDegree,
    expansion, fun i => ⟨conjugateRoot i, conjugatePolynomial i⟩, ?_⟩
  rintro i j ⟨M, positiveM, torsion⟩
  have torsionInField : (α i / α j) ^ M = 1 := by
    apply σ.injective
    rw [map_pow, map_div₀, map_one]
    exact torsion
  have killedInField : (α i / α j) ^ skolemResiduePeriod k = 1 :=
    rootOfUnityKilledBySkolemPeriod fieldDegree ⟨M, positiveM, torsionInField⟩
  unfold γ
  rw [← map_div₀, ← map_pow, killedInField, map_one]

-- Project 03 · P.M35734 · lines 196–199 · adapted
/-- The Skolem period is a positive factorial and kills every torsion ratio
in the expansion. Thus the grouping argument applies to each residue. -/
theorem existsClassFormDecomposition : ClassFormDecompositionExists := by
  intro k H a u recurrence r _
  obtain ⟨n, γ, μ, R, π, distinct, nonzero, totalMultiplicity, degreeBound, expansion,
      conjugates, killsTorsion⟩ := existsConjugationStableExpansion recurrence
  have positiveStep : 0 < skolemResiduePeriod k := Nat.factorial_pos _
  exact classFormOfRootExpansion π distinct nonzero totalMultiplicity degreeBound
    expansion conjugates positiveStep killsTorsion r

end SkolemPositivityTeaching
