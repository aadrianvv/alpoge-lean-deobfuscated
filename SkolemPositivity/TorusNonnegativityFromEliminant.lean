import P.Roth.T.TorusMinimumEliminationPolynomial
import SkolemPositivity.PropagateStableNonnegativity

/-!
# From a nonvanishing eliminant to a nonnegative torus minimum

Start with the continuous minimum over the compact torus. Its value is
a root of the specialized leading polynomial. Remove the largest power
of the value variable that divides that polynomial before specialization:
the remaining constant term is the eliminant. The minimum now satisfies
the root-or-zero condition needed for the connected-ray argument.
-/

noncomputable section

namespace SkolemPositivityTeaching

open ArithmeticCore.Roth2.Positivity2 ArithmeticCore.Roth2.Subspace2
open Filter Polynomial

-- The Edition still supplies the determinant relation at a minimizer. The
-- topological and specialization steps connecting it to the cutoff are below.
private theorem compactUnitTorus (s : ℕ) :
    IsCompact {z : Fin s → ℂ | IsOnUnitTorus z} := by
  have asFiniteProduct : {z : Fin s → ℂ | IsOnUnitTorus z} =
      Set.pi Set.univ (fun _ => Metric.sphere (0 : ℂ) 1) := by
    ext z
    simp [IsOnUnitTorus]
  rw [asFiniteProduct]
  exact isCompact_univ_pi fun _ => isCompact_sphere 0 1

private theorem continuousLaurentFamily {S : Type} [CommRing S] {s m : ℕ}
    (σ : S →+* ℂ) (coefficients : Fin m → S[X]) (exponents : Fin m → Fin s → ℤ) :
    Continuous fun q : ℝ × {z : Fin s → ℂ // IsOnUnitTorus z} =>
      (laurentPolyEval (fun i => (coefficients i).eval₂ σ (q.1 : ℂ)) exponents q.2.val).re := by
  have coordinateNonzero : ∀ (z : {z : Fin s → ℂ // IsOnUnitTorus z}) (j : Fin s),
      z.val j ≠ 0 := by
    intro z j vanishes
    have unitNorm := z.property j
    rw [vanishes, norm_zero] at unitNorm
    exact zero_ne_one unitNorm
  unfold laurentPolyEval monomialEval
  refine Complex.continuous_re.comp (continuous_finsetSum _ fun i _ => ?_)
  refine Continuous.mul ?_ (continuous_finsetProd _ fun j _ => ?_)
  · have coefficientEvaluation :
        (fun q : ℝ × {z : Fin s → ℂ // IsOnUnitTorus z} =>
          (coefficients i).eval₂ σ (q.1 : ℂ)) =
        fun q => ((coefficients i).map σ).eval (q.1 : ℂ) := by
      funext q
      rw [eval_map]
    rw [coefficientEvaluation]
    exact ((coefficients i).map σ).continuous.comp
      (Complex.continuous_ofReal.comp continuous_fst)
  · exact Continuous.zpow₀ ((continuous_apply j).comp
      (continuous_subtype_val.comp continuous_snd)) _ fun q => Or.inl (coordinateNonzero q.2 j)

/-- Specializing the coefficients commutes with the determinant that defines
the bivariate characteristic polynomial. -/
private theorem mapBivariateCharacteristicPolynomial {R S : Type} [CommRing R] [CommRing S]
    (f : R →+* S) {ι : Type} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι R[X]) :
    polyCharPoly (A.map (Polynomial.map f)) = (polyCharPoly A).map (mapRingHom f) := by
  have mapConstant : (mapRingHom f).comp (C : R →+* R[X]) = (C : S →+* S[X]).comp f :=
    RingHom.ext fun z => by simp
  have mappedDeterminant := RingHom.map_det (mapRingHom (mapRingHom f))
    (Matrix.of fun a b => (if a = b then C X else 0) - (A a b).map (C : R →+* R[X]))
  rw [coe_mapRingHom] at mappedDeterminant
  unfold polyCharPoly
  rw [mappedDeterminant]
  congr 1
  ext a b
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply]
  split_ifs <;> simp [Polynomial.map_map, mapConstant]

private def minimumValue {Z : Type} (value : ℝ → Z → ℝ) (x : ℝ) : ℝ :=
  sInf (value x '' Set.univ)

/-- A jointly continuous family on a nonempty compact space has a continuous,
attained minimum. -/
private theorem continuousAttainedMinimum {Z : Type} [TopologicalSpace Z]
    [CompactSpace Z] [Nonempty Z] (value : ℝ → Z → ℝ)
    (valueContinuous : Continuous (Function.uncurry value)) :
    Continuous (minimumValue value) ∧
      ∀ x, ∃ minimizer, value x minimizer = minimumValue value x ∧
        ∀ z, minimumValue value x ≤ value x z := by
  refine ⟨isCompact_univ.continuous_sInf valueContinuous, ?_⟩
  intro x
  have rangeCompact : IsCompact (value x '' Set.univ) :=
    isCompact_univ.image (valueContinuous.comp (Continuous.prodMk_right x))
  obtain ⟨sample⟩ := (inferInstance : Nonempty Z)
  have domainNonempty : (Set.univ : Set Z).Nonempty := ⟨sample, Set.mem_univ _⟩
  obtain ⟨minimizer, -, attainsMinimum⟩ :=
    rangeCompact.sInf_mem (domainNonempty.image (value x))
  exact ⟨minimizer, attainsMinimum,
    fun z => csInf_le rangeCompact.bddBelow ⟨z, Set.mem_univ _, rfl⟩⟩

private def evaluateBivariate {S : Type} [CommRing S] (p : S[X][X])
    (σ : S →+* ℂ) (x y : ℝ) : ℂ :=
  (p.map (eval₂RingHom σ (x : ℂ))).eval (y : ℂ)

private theorem continuousBivariateEvaluation {S : Type} [CommRing S] (p : S[X][X])
    (σ : S →+* ℂ) : Continuous (Function.uncurry (evaluateBivariate p σ)) := by
  have evaluationAsSum : Function.uncurry (evaluateBivariate p σ) =
      fun q : ℝ × ℝ => ∑ j ∈ Finset.range (p.natDegree + 1),
        ((p.coeff j).map σ).eval (q.1 : ℂ) * (q.2 : ℂ) ^ j := by
    funext q
    simp only [Function.uncurry, evaluateBivariate]
    rw [eval_eq_sum_range' (lt_of_le_of_lt natDegree_map_le (Nat.lt_succ_self _))]
    simp [coeff_map, eval_map]
  rw [evaluationAsSum]
  exact continuous_finsetSum _ fun j _ =>
    (((p.coeff j).map σ).continuous.comp (Complex.continuous_ofReal.comp continuous_fst)).mul
      ((Complex.continuous_ofReal.comp continuous_snd).pow j)

/-- Removing the powers of the value variable that are forced to divide the
polynomial leaves its trailing coefficient as the constant term. -/
private theorem factorOutForcedZero {S : Type} [CommRing S] [Nontrivial S]
    (p : S[X][X]) :
    ∃ reduced : S[X][X], p = X ^ p.natTrailingDegree * reduced ∧
      reduced.coeff 0 = p.trailingCoeff := by
  obtain ⟨reduced, factorization⟩ : X ^ p.natTrailingDegree ∣ p :=
    X_pow_dvd_iff.2 fun _ degreeTooSmall => coeff_eq_zero_of_lt_natTrailingDegree degreeTooSmall
  refine ⟨reduced, factorization, ?_⟩
  have coefficientAtFirstDegree :=
    congrArg (fun q : S[X][X] => q.coeff p.natTrailingDegree) factorization
  simp only [coeff_X_pow_mul', le_refl, ite_true, Nat.sub_self] at coefficientAtFirstDegree
  exact coefficientAtFirstDegree.symm

private theorem rootOfProductIsZeroOrReducedRoot {S : Type} [CommRing S]
    {p reduced : S[X][X]} (σ : S →+* ℂ) {x y : ℝ}
    (factorization : p = X ^ p.natTrailingDegree * reduced)
    (vanishes : evaluateBivariate p σ x y = 0) :
    y = 0 ∨ evaluateBivariate reduced σ x y = 0 := by
  unfold evaluateBivariate at vanishes
  rw [factorization, Polynomial.map_mul, Polynomial.map_pow, map_X, eval_mul, eval_pow,
    eval_X] at vanishes
  rcases mul_eq_zero.mp vanishes with zeroPower | reducedRoot
  · exact Or.inl (by exact_mod_cast (pow_eq_zero_iff'.mp zeroPower).1)
  · exact Or.inr reducedRoot

-- Project 03 · P.M15772 · lines 193–275 · w285871 · adapted
/-- A nonvanishing eliminant lets the eventual nonnegativity of the torus
family propagate to every parameter strictly after the cutoff. -/
theorem torusNonnegativeAfterEliminantCutoff {S : Type} [CommRing S] [Nontrivial S]
    {s m : ℕ} (exponentBound : ℕ) (coefficients : Fin m → S[X])
    (exponents : Fin m → Fin s → ℤ) (exponentsBounded : ∀ i j, |exponents i j| ≤ exponentBound)
    (σ : S →+* ℂ) {cutoff : ℝ}
    (realOnTorus : ∀ (x : ℝ) (z : Fin s → ℂ), IsOnUnitTorus z →
      (laurentPolyEval (fun i => (coefficients i).eval₂ σ (x : ℂ)) exponents z).im = 0)
    (eliminantNonzero : ∀ x : ℝ, cutoff < x →
      (torusEliminationPolynomial exponentBound coefficients exponents).eval₂ σ (x : ℂ) ≠ 0)
    (eventuallyNonnegative : ∀ᶠ x : ℝ in atTop, ∀ z : Fin s → ℂ, IsOnUnitTorus z →
      0 ≤ (laurentPolyEval (fun i => (coefficients i).eval₂ σ (x : ℂ)) exponents z).re)
    {x : ℝ} (afterCutoff : cutoff < x) {z : Fin s → ℂ} (onTorus : IsOnUnitTorus z) :
    0 ≤ (laurentPolyEval (fun i => (coefficients i).eval₂ σ (x : ℂ)) exponents z).re := by
  classical
  have : CompactSpace {w : Fin s → ℂ // IsOnUnitTorus w} :=
    isCompact_iff_compactSpace.mp (compactUnitTorus s)
  have : Nonempty {w : Fin s → ℂ // IsOnUnitTorus w} :=
    ⟨⟨fun _ => 1, fun _ => by simp⟩⟩
  let torusValue : ℝ → {w : Fin s → ℂ // IsOnUnitTorus w} → ℝ :=
    fun t w => (laurentPolyEval (fun i => (coefficients i).eval₂ σ (t : ℂ)) exponents w.val).re
  obtain ⟨minimumContinuous, attained⟩ :=
    continuousAttainedMinimum torusValue (continuousLaurentFamily σ coefficients exponents)
  let leading := (polyCharPoly (laurentReductionMatrix exponentBound coefficients exponents)).leadingCoeff
  obtain ⟨reduced, factorization, reducedConstant⟩ := factorOutForcedZero leading
  have constantIsEliminant :
      reduced.coeff 0 = torusEliminationPolynomial exponentBound coefficients exponents :=
    reducedConstant
  have equationNonzeroAtZero : ∀ t, cutoff < t → evaluateBivariate reduced σ t 0 ≠ 0 := by
    intro t ht
    simpa only [evaluateBivariate, Complex.ofReal_zero, ← coeff_zero_eq_eval_zero,
      coeff_map, constantIsEliminant, coe_eval₂RingHom] using eliminantNonzero t ht
  have minimumIsZeroOrRoot : ∀ t, cutoff < t →
      minimumValue torusValue t = 0 ∨ evaluateBivariate reduced σ t (minimumValue torusValue t) = 0 := by
    intro t ht
    obtain ⟨minimizer, attainsMinimum, belowEveryValue⟩ := attained t
    let specialize := eval₂RingHom σ (t : ℂ)
    have rootAtMinimizer := leading_coeff_vanishes_at_torus_min
      exponentBound coefficients exponents exponentsBounded specialize
      (fun w hw => realOnTorus t w hw) minimizer.property (fun w hw => by
        change torusValue t minimizer ≤ torusValue t ⟨w, hw⟩
        rw [attainsMinimum]
        exact belowEveryValue ⟨w, hw⟩)
    -- The eliminant survives specialization, so the specialized leading
    -- coefficient is still the specialization of the original leading one.
    have leadingSurvives : leading.map specialize ≠ 0 := by
      intro disappears
      have vanishingCoefficient :=
        congrArg (fun q : ℂ[X] => q.coeff leading.natTrailingDegree) disappears
      simp only [coeff_map, coeff_zero] at vanishingCoefficient
      exact eliminantNonzero t ht vanishingCoefficient
    rw [mapBivariateCharacteristicPolynomial, leadingCoeff_map_of_leadingCoeff_ne_zero _ (by
      rw [coe_mapRingHom]
      exact leadingSurvives)] at rootAtMinimizer
    have rootAtMinimum : evaluateBivariate leading σ t (minimumValue torusValue t) = 0 := by
      change evaluateBivariate leading σ t (torusValue t minimizer) = 0 at rootAtMinimizer
      rwa [attainsMinimum] at rootAtMinimizer
    exact rootOfProductIsZeroOrReducedRoot σ factorization rootAtMinimum
  have eventuallyMinimumNonnegative : ∀ᶠ t : ℝ in atTop, 0 ≤ minimumValue torusValue t := by
    filter_upwards [eventuallyNonnegative] with t nonnegativeAtT
    obtain ⟨minimizer, attainsMinimum, -⟩ := attained t
    rw [← attainsMinimum]
    exact nonnegativeAtT minimizer.val minimizer.property
  have minimumNonnegative := propagateNonnegativityAlongOpenRay minimumContinuous.continuousOn
    (fun _ _ => (continuousBivariateEvaluation reduced σ).continuousAt) equationNonzeroAtZero
    minimumIsZeroOrRoot eventuallyMinimumNonnegative afterCutoff
  obtain ⟨-, -, belowEveryValue⟩ := attained x
  exact minimumNonnegative.trans (belowEveryValue ⟨z, onTorus⟩)

end SkolemPositivityTeaching
