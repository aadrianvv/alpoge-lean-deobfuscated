module

public import Mathlib.Algebra.Order.Ring.IsNonarchimedean
public import Mathlib.Algebra.Ring.GeomSum
public import Mathlib.NumberTheory.Padics.Complex

@[expose] public section

/-!
Project 01 · a local step in the Lang–Silverman ground-field argument.

Pull back a p-adic norm. Then compare a geometric sum at a quotient of
nearby roots with the same sum at 1. When the exponent is a local unit,
the geometric sum cannot vanish.
-/

set_option autoImplicit false

namespace PrimeToPUnityTeaching

-- project-01 · P.M18145 · lines 20–28 · w031609 · adapted
/-- Pull back the norm and compute the two alternatives for natural numbers over p. -/
theorem absoluteValueFromPadicEmbedding {F : Type} [Field F] {p : ℕ} [Fact p.Prime]
    (e : F →+* PadicAlgCl p) :
    ∃ v : AbsoluteValue F ℝ, IsNonarchimedean v ∧ (∀ z, v z = ‖e z‖) ∧
      ∀ n : ℕ, (p ∣ n → ‖e n‖ < 1) ∧ (¬ p ∣ n → v n = 1) := by
  let v : AbsoluteValue F ℝ := (NormedField.toAbsoluteValue (PadicAlgCl p)).comp e.injective
  have evaluates (z : F) : v z = ‖e z‖ := rfl
  have agreesOnNaturals (n : ℕ) : v n = ‖(n : ℚ_[p])‖ := by
    calc
      v n = ‖e (n : F)‖ := evaluates _
      _ = ‖algebraMap ℚ_[p] (PadicAlgCl p) (n : ℚ_[p])‖ := by rw [map_natCast, map_natCast]
      _ = ‖(n : ℚ_[p])‖ := norm_algebraMap' (PadicAlgCl p) (n : ℚ_[p])
  refine ⟨v, ?_, evaluates, fun n => ⟨?_, ?_⟩⟩
  · intro a b
    simpa only [evaluates, map_add] using IsUltrametricDist.norm_add_le_max (e a) (e b)
  · intro divides
    rw [← evaluates, agreesOnNaturals]
    exact Padic.norm_natCast_lt_one_iff.mpr divides
  · intro primeToP
    rw [agreesOnNaturals, Padic.norm_natCast_eq_one_iff]
    exact (Nat.Prime.coprime_iff_not_dvd Fact.out).mpr primeToP

-- project-01 · P.M80873 · lines 20–36 · finite-sum reformulation
/-- A common nonnegative bound on the terms also bounds their ultrametric sum. -/
private theorem finiteSumBound {F I : Type} [Field F] (v : AbsoluteValue F ℝ)
    (ultrametric : IsNonarchimedean v) (s : Finset I) (x : I → F) {bound : ℝ}
    (boundNonneg : 0 ≤ bound) (termBound : ∀ i ∈ s, v (x i) ≤ bound) :
    v (∑ i ∈ s, x i) ≤ bound := by
  rcases s.eq_empty_or_nonempty with empty | nonempty
  · simpa [empty] using boundNonneg
  · obtain ⟨i, inside, dominates⟩ := ultrametric.finset_image_add_of_nonempty x nonempty
    exact dominates.trans (termBound i inside)

-- project-01 · P.M80873 · lines 6–41 · w579535 · adapted
/-- Equally powered roots that are closer than one coincide when the exponent is a unit. -/
theorem rootsOfUnityEqOfDistanceLtOne {F : Type} [Field F] (v : AbsoluteValue F ℝ)
    (ultrametric : IsNonarchimedean v) {n : ℕ} (exponentUnit : v n = 1) {ζ η : F}
    (zetaRoot : ζ ^ n = 1) (etaRoot : η ^ n = 1)
    (close : v ζ ≤ 1 → v (η - ζ) < 1) : η = ζ := by
  have nNonzero : n ≠ 0 := by
    intro nZero
    simp [nZero] at exponentUnit
  have rootNorm (x : F) (root : x ^ n = 1) : v x = 1 :=
    (pow_eq_one_iff_of_nonneg (v.nonneg x) nNonzero).mp (by rw [← map_pow, root, map_one])
  have zetaNonzero : ζ ≠ 0 := by
    intro zetaZero
    simpa [zetaZero] using rootNorm ζ zetaRoot
  let u := η / ζ
  have uRoot : u ^ n = 1 := by rw [div_pow, etaRoot, zetaRoot, div_one]
  have uNearOne : v (u - 1) < 1 := by
    have scaledDifference : (u - 1) * ζ = η - ζ := by
      rw [sub_mul, div_mul_cancel₀ η zetaNonzero, one_mul]
    have closeScaled := close (rootNorm ζ zetaRoot).le
    rwa [← scaledDifference, map_mul, rootNorm ζ zetaRoot, mul_one] at closeScaled
  let series (k : ℕ) : F := ∑ i ∈ Finset.range k, u ^ i
  have seriesBound (k : ℕ) : v (series k) ≤ 1 :=
    finiteSumBound v ultrametric (Finset.range k) (fun i => u ^ i) zero_le_one
      (fun i _ => by rw [map_pow, rootNorm u uRoot, one_pow])
  have powerNearOne (i : ℕ) : v (u ^ i - 1) ≤ v (u - 1) := by
    rw [← mul_geom_sum, map_mul]
    exact (mul_le_mul_of_nonneg_left (seriesBound i) (v.nonneg _)).trans_eq (mul_one _)
  have seriesNearExponent : v (series n - (n : F)) ≤ v (u - 1) := by
    have := finiteSumBound v ultrametric (Finset.range n) (fun i => u ^ i - 1)
      (v.nonneg _) (fun i _ => powerNearOne i)
    simpa only [series, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_one] using this
  have seriesUnit : v (series n) = 1 := by
    have errorSmaller : v (series n - (n : F)) < v n := by
      rw [exponentUnit]
      exact seriesNearExponent.trans_lt uNearOne
    calc
      v (series n) = v ((series n - (n : F)) + (n : F)) := by rw [sub_add_cancel]
      _ = max (v (series n - (n : F))) (v n) :=
        ultrametric.add_eq_max_of_ne v.map_neg errorSmaller.ne
      _ = 1 := (max_eq_right errorSmaller.le).trans exponentUnit
  have seriesNonzero : series n ≠ 0 := by
    intro seriesZero
    simp [seriesZero] at seriesUnit
  have productZero : (u - 1) * series n = 0 :=
    (mul_geom_sum u n).trans (sub_eq_zero.mpr uRoot)
  have uEqOne : u = 1 :=
    sub_eq_zero.mp ((mul_eq_zero.mp productZero).resolve_right seriesNonzero)
  exact (div_eq_iff zetaNonzero).mp uEqOne |>.trans (one_mul ζ)

end PrimeToPUnityTeaching
