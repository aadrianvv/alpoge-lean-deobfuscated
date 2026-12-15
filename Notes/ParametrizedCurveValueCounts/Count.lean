import P.Arithmetic.C.CurveValueSqrtCounting

/-!
For a polynomially parametrized curve, substitute its coordinates into
the function being counted. The result is a polynomial in one integer
parameter. Constant values contribute at most one extra value; degree
at least two gives the existing square-root bound. In degree one the
affine inverse gives a polynomial section, not a sparse set of values.
-/

set_option autoImplicit false

open ArithmeticCore.Deduction2.BinaryValues2
open ArithmeticCore.Deduction2.BinaryValues2.CurveValueCount
open scoped Polynomial

namespace ParametrizedCurveValueCounts

/-- An affine value polynomial gives a section which recovers each parameterized point. -/
private theorem sectionOfDegreeOne (f : BinaryPolynomial2) (p q : ℚ[X])
    (degreeOne : (MvPolynomial.aeval ![p, q] f).natDegree = 1) :
    ∃ ℓ : ℚ[X] × ℚ[X], MvPolynomial.aeval ![ℓ.1, ℓ.2] f = Polynomial.X ∧
      ∀ t : ℚ,
        (ℓ.1.eval ((MvPolynomial.aeval ![p, q] f).eval t),
          ℓ.2.eval ((MvPolynomial.aeval ![p, q] f).eval t)) =
        (p.eval t, q.eval t) := by
  let g := MvPolynomial.aeval ![p, q] f
  change g.natDegree = 1 at degreeOne
  let a := g.coeff 1
  let b := g.coeff 0
  have affineForm : g = Polynomial.C a * Polynomial.X + Polynomial.C b :=
    Polynomial.eq_X_add_C_of_natDegree_le_one degreeOne.le
  have nonzeroSlope : a ≠ 0 := by
    intro slopeZero
    have constantForm : g = Polynomial.C b := by rw [affineForm, slopeZero]; simp
    rw [constantForm] at degreeOne
    simp at degreeOne
  let s : ℚ[X] := Polynomial.C a⁻¹ * (Polynomial.X - Polynomial.C b)
  have scalarInverse : (Polynomial.C a : ℚ[X]) * Polynomial.C a⁻¹ = 1 := by
    rw [← map_mul, mul_inv_cancel₀ nonzeroSlope, map_one]
  -- First compose in the order that makes the pair a section of f.
  have rightInverse : g.comp s = Polynomial.X := by
    calc
      g.comp s = Polynomial.C a * s + Polynomial.C b := by
        change Polynomial.eval₂ Polynomial.C s g = _
        rw [affineForm, Polynomial.eval₂_add, Polynomial.eval₂_mul,
          Polynomial.eval₂_C, Polynomial.eval₂_X, Polynomial.eval₂_C]
      _ = (Polynomial.C a * Polynomial.C a⁻¹) * (Polynomial.X - Polynomial.C b) +
          Polynomial.C b := by
        change Polynomial.C a * (Polynomial.C a⁻¹ * (Polynomial.X - Polynomial.C b)) +
          Polynomial.C b = _
        rw [mul_assoc]
      _ = Polynomial.X := by rw [scalarInverse, one_mul, sub_add_cancel]
  -- Compose in the other order to recover a parameter before evaluating.
  have leftInverse : s.comp g = Polynomial.X := by
    change (Polynomial.C a⁻¹ * (Polynomial.X - Polynomial.C b)).comp g = _
    rw [Polynomial.mul_comp, Polynomial.sub_comp, Polynomial.C_comp, Polynomial.X_comp,
      Polynomial.C_comp, affineForm, add_sub_cancel_right, ← mul_assoc,
      mul_comm (Polynomial.C a⁻¹) (Polynomial.C a), scalarInverse, one_mul]
  refine ⟨(p.comp s, q.comp s), ?_, ?_⟩
  · rw [aeval_comp_param]
    exact rightInverse
  · intro t
    change ((p.comp s).eval (g.eval t), (q.comp s).eval (g.eval t)) = _
    have recoversParameter : s.eval (g.eval t) = t := by
      simpa only [Polynomial.eval_comp, Polynomial.eval_X] using
        congrArg (Polynomial.eval t) leftInverse
    simp only [Polynomial.eval_comp, recoversParameter]

/-- A fixed number of exceptional values is absorbed in the same bound when N ≥ 1. -/
private theorem finiteBoundScales {C N : ℝ} (nonnegative : 0 ≤ C) (rangeAtLeastOne : 1 ≤ N) :
    C ≤ C * N ^ (1 / 2 : ℝ) :=
  le_mul_of_one_le_right nonnegative (Real.one_le_rpow rangeAtLeastOne (by norm_num))

-- Project 07 · P.M20918 · lines 196–272 · adapted

/-- Count distinct values on the curve off polynomial sections, given integer parameters. -/
theorem sqrtCountParamCurve (derivativeCount : PolyDerivLowerCount)
    (f G : BinaryPolynomial2) (p₀ q₀ : ℚ[X]) (E : Finset (ℤ × ℤ))
    (pointParameter : ∀ z : ℤ × ℤ, val G z = 0 → z ∉ E →
      ∃ t : ℤ, (p₀.eval (t : ℚ), q₀.eval (t : ℚ)) = ((z.1 : ℚ), (z.2 : ℚ))) :
    ∃ L : Finset (ℚ[X] × ℚ[X]), (∀ ℓ ∈ L, MvPolynomial.aeval ![ℓ.1, ℓ.2] f = Polynomial.X) ∧
      ∃ C : ℝ, CurveValueCountBound f G L C := by
  classical
  let g := MvPolynomial.aeval ![p₀, q₀] f
  let V := E.image (val f)
  have liftValue {r : ℚ} {z : ℤ × ℤ} (onCurve : val G z = 0)
      (isValue : val f z = r) (ordinary : r ∉ V) :
      ∃ t : ℤ, g.eval (t : ℚ) = r ∧
        (p₀.eval (t : ℚ), q₀.eval (t : ℚ)) = ((z.1 : ℚ), (z.2 : ℚ)) := by
    have outside : z ∉ E := by
      intro specialPoint
      apply ordinary
      rw [← isValue]
      exact Finset.mem_image_of_mem _ specialPoint
    obtain ⟨t, givesPoint⟩ := pointParameter z onCurve outside
    refine ⟨t, ?_, givesPoint⟩
    change (MvPolynomial.aeval ![p₀, q₀] f).eval (t : ℚ) = r
    rw [eval_aeval_param, givesPoint]
    exact isValue
  by_cases nonlinear : 2 ≤ g.natDegree
  · -- Every ordinary value is a value of one polynomial at an integer input.
    obtain ⟨C, count⟩ := poly_values_sqrt_count derivativeCount g nonlinear
    refine ⟨∅, by simp, V.card + C, ?_⟩
    intro N rangeAtLeastOne T values
    refine card_le_with_exceptions V (fun r => ∃ t : ℤ, g.eval (t : ℚ) = r)
      C count N rangeAtLeastOne T (fun r hr => ⟨(values r hr).1, ?_⟩)
    intro ordinary
    obtain ⟨z, onCurve, isValue, -⟩ := (values r hr).2
    obtain ⟨t, ht, -⟩ := liftValue onCurve isValue ordinary
    exact ⟨t, ht⟩
  by_cases linear : g.natDegree = 1
  · -- The affine inverse gives a section; uncovered values are all exceptional.
    obtain ⟨ℓ, isSection, recoversPoint⟩ := sectionOfDegreeOne f p₀ q₀ linear
    refine ⟨{ℓ}, ?_, (V.card : ℝ), ?_⟩
    · intro l hl
      rw [Finset.mem_singleton] at hl
      simpa only [hl] using isSection
    intro N rangeAtLeastOne T values
    have onlyExceptional : T ⊆ V := by
      intro r hr
      by_contra ordinary
      obtain ⟨z, onCurve, isValue, avoidsSections⟩ := (values r hr).2
      obtain ⟨t, valueAtParameter, givesPoint⟩ := liftValue onCurve isValue ordinary
      apply avoidsSections ℓ (Finset.mem_singleton_self _)
      rw [← valueAtParameter]
      exact (recoversPoint (t : ℚ)).trans givesPoint
    have cardBound : (T.card : ℝ) ≤ V.card := by
      exact_mod_cast Finset.card_le_card onlyExceptional
    exact cardBound.trans (finiteBoundScales (Nat.cast_nonneg _) rangeAtLeastOne)
  · -- A constant polynomial adds at most one ordinary value.
    have constantDegree : g.natDegree = 0 := by omega
    refine ⟨∅, by simp, V.card + 1, ?_⟩
    intro N rangeAtLeastOne T values
    have atMostOneExtraValue : T ⊆ insert (g.coeff 0) V := by
      intro r hr
      by_cases exceptional : r ∈ V
      · exact Finset.mem_insert_of_mem exceptional
      · obtain ⟨z, onCurve, isValue, -⟩ := (values r hr).2
        obtain ⟨t, valueAtParameter, -⟩ := liftValue onCurve isValue exceptional
        have constantValue : r = g.coeff 0 := by
          rw [← valueAtParameter]
          nth_rewrite 1 [Polynomial.eq_C_of_natDegree_eq_zero constantDegree]
          exact Polynomial.eval_C
        exact Finset.mem_insert.mpr (Or.inl constantValue)
    have cardBound : (T.card : ℝ) ≤ V.card + 1 := by
      exact_mod_cast (Finset.card_le_card atMostOneExtraValue).trans (Finset.card_insert_le (g.coeff 0) V)
    exact cardBound.trans (finiteBoundScales (by positivity) rangeAtLeastOne)

end ParametrizedCurveValueCounts
