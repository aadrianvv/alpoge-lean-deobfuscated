module
public import P.Consequences.Q.QExpansionShiftAndSummability
public import P.Consequences.C.CyclotomicIntegersFrobeniusCongruence
public import P.Consequences.H.HeckeDilationQExpansions
public import Mathlib.RingTheory.PowerSeries.Expand
public import Mathlib.Algebra.CharP.Quotient
public import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions
public import Mathlib.Tactic.Ring

@[expose] public section

namespace ShiftedQSeriesFrobeniusTeaching

open ArithmeticResults UpperHalfPlane PowerSeries

/-- At each index, the Cauchy products and the formal product have the same term.
Project 04, P.M89716:11–30. -/
theorem shiftedExpansionProduct {p A B : ℕ} [Fact p.Prime] {f g : ℍ → ℂ}
    {φ ψ : ℂ⟦X⟧}
    (expansionF : HasShiftedQExpansion2 p A f fun n => coeff n φ)
    (expansionG : HasShiftedQExpansion2 p B g fun n => coeff n ψ) :
    HasShiftedQExpansion2 p (A + B) (fun τ => f τ * g τ) fun n => coeff n (φ * ψ) := by
  refine ⟨expansionF.1.mul expansionG.1, fun τ => ?_⟩
  let q := Function.Periodic.qParam p τ
  let termsF := fun n => coeff n φ * q ^ n
  let termsG := fun n => coeff n ψ * q ^ n
  have pPositive := (Fact.out : p.Prime).pos
  have sumNormF : Summable fun n => ‖termsF n‖ :=
    expansionF.summable_norm_terms pPositive τ
  have sumNormG : Summable fun n => ‖termsG n‖ :=
    expansionG.summable_norm_terms pPositive τ
  have sameTerm (n : ℕ) :
      coeff n (φ * ψ) * q ^ n =
        ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal n, termsF ij.1 * termsG ij.2 := by
    rw [coeff_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun ij onAntidiagonal => ?_
    have sumIndices := Finset.HasAntidiagonal.mem_antidiagonal.mp onAntidiagonal
    dsimp [termsF, termsG]
    rw [← sumIndices, pow_add]
    ring
  have productSum :
      HasSum (fun n => ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal n,
        termsF ij.1 * termsG ij.2) ((∑' n, termsF n) * (∑' n, termsG n)) := by
    rw [tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm sumNormF sumNormG]
    exact (summable_norm_sum_mul_antidiagonal_of_summable_norm sumNormF sumNormG).of_norm.hasSum
  change HasSum (fun n => coeff n (φ * ψ) * q ^ n) (q ^ (A + B) * (f τ * g τ))
  simp_rw [sameTerm]
  have sumF : (∑' n, termsF n) = q ^ A * f τ := (expansionF.2 τ).tsum_eq
  have sumG : (∑' n, termsG n) = q ^ B * g τ := (expansionG.2 τ).tsum_eq
  rw [sumF, sumG] at productSum
  convert productSum using 1
  rw [pow_add]
  ring

/-- Raise the whole series; the shift scales by the same exponent.
Project 04, P.M89716:32–45. -/
theorem shiftedExpansionPower {p A : ℕ} [Fact p.Prime] {f : ℍ → ℂ} {β : ℕ → ℂ}
    (expansion : HasShiftedQExpansion2 p A f β) (k : ℕ) :
    HasShiftedQExpansion2 p (k * A) (fun τ => f τ ^ k) fun n => coeff n (mk β ^ k) := by
  have expansionAsSeries : HasShiftedQExpansion2 p A f fun n => coeff n (mk β) := by
    simpa only [coeff_mk] using expansion
  induction k with
  | zero =>
    refine ⟨expansion.1.pow 0, fun τ => ?_⟩
    simp only [pow_zero, zero_mul, mul_one, coeff_one]
    convert hasSum_ite_eq 0 (1 : ℂ) using 1
    funext n
    split_ifs <;> simp_all
  | succ k inductionExpansion =>
    simpa only [← pow_succ, ← add_one_mul] using
      shiftedExpansionProduct inductionExpansion expansionAsSeries

/-- In characteristic ℓ, powering expands X to X^ℓ and raises each coefficient.
Apply that identity to the formal series over the quotient, without truncating.
Project 04, P.M89716:47–67. -/
theorem coefficientPowerModPrime {R : Type*} [CommRing R] {ℓ : ℕ} (prime : ℓ.Prime)
    (φ : R⟦X⟧) (n : ℕ) :
    coeff n (φ ^ ℓ) - (if ℓ ∣ n then coeff (n / ℓ) φ ^ ℓ else 0) ∈ Ideal.span {(ℓ : R)} := by
  by_cases unit : IsUnit (ℓ : R)
  · rw [Ideal.span_singleton_eq_top.2 unit]
    exact Submodule.mem_top
  let I := Ideal.span {(ℓ : R)}
  let reduce := Ideal.Quotient.mk I
  let reducedSeries := map reduce φ
  let : Fact ℓ.Prime := ⟨prime⟩
  let : CharP (R ⧸ I) ℓ := CharP.quotient R ℓ unit
  have reducePower :
      map reduce (φ ^ ℓ) = map (frobenius (R ⧸ I) ℓ) (reducedSeries.expand ℓ prime.ne_zero) := by
    rw [map_pow, map_frobenius_expand]
  change coeff n (φ ^ ℓ) - (if ℓ ∣ n then coeff (n / ℓ) φ ^ ℓ else 0) ∈ I
  rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, sub_eq_zero]
  change reduce _ = reduce _
  rw [← coeff_map, reducePower, coeff_map, coeff_expand]
  by_cases divides : ℓ ∣ n
  · simp only [divides, ite_true, frobenius_def, coeff_map, map_pow, reducedSeries]
  · simp only [divides, ite_false, map_zero]

/-- View divisibility in a subring as membership in the complex additive subgroup
of its ℓ-multiples. Project 04, P.M89716:69–72. -/
theorem castIdealMultiple {S : Subring ℂ} {ℓ : ℕ} {a : S}
    (multiple : a ∈ Ideal.span {(ℓ : S)}) : (a : ℂ) ∈ multipleSubgroup S ℓ := by
  obtain ⟨quotient, rfl⟩ := Ideal.mem_span_singleton'.1 multiple
  exact ⟨quotient, quotient.2, by push_cast; ring⟩

/-- Subtract the Galois-twisted expansion dilated by ℓ from the ℓth power.
Both have shift ℓ*A; their coefficient difference is an ℓ-multiple in the
cyclotomic integers. Project 04, P.M89716:74–105. -/
theorem powerMinusDilatedTwist (p ℓ : ℕ) [Fact p.Prime] (prime : ℓ.Prime)
    {σ : ℂ ≃+* ℂ} (generatorAction : σ (rootOfUnity p) = rootOfUnity p ^ ℓ)
    {A : ℕ} {f f' : ℍ → ℂ} {β : ℕ → ℂ}
    (integral : ∀ n, β n ∈ cyclotomicIntegers p)
    (expansion : HasShiftedQExpansion2 p A f β)
    (twisted : HasShiftedQExpansion2 p A f' fun n => σ (β n)) :
    HasQExpansionIn p (multipleSubgroup (cyclotomicIntegers p) ℓ) fun τ =>
      f τ ^ ℓ - f' (heckeAction ℓ none τ) := by
  let S := cyclotomicIntegers p
  let integralSeries : S⟦X⟧ := mk fun n => ⟨β n, integral n⟩
  have castSeries : map S.subtype integralSeries = mk β := by
    ext n
    simp [integralSeries]
  let powerCoeff := fun n => coeff n (mk β ^ ℓ)
  let twistCoeff := fun n => if ℓ ∣ n then σ (β (n / ℓ)) else 0
  let frobeniusCoeff := fun n => if ℓ ∣ n then β (n / ℓ) ^ ℓ else 0
  have powerCongruence (n : ℕ) :
      powerCoeff n - frobeniusCoeff n ∈ multipleSubgroup S ℓ := by
    have castPower : S.subtype (coeff n (integralSeries ^ ℓ)) = powerCoeff n := by
      rw [← coeff_map, map_pow, castSeries]
    have castFrobenius :
        S.subtype (if ℓ ∣ n then coeff (n / ℓ) integralSeries ^ ℓ else 0) =
          frobeniusCoeff n := by
      by_cases divides : ℓ ∣ n
      · simp [divides, integralSeries, frobeniusCoeff]
      · simp [divides, frobeniusCoeff]
    have multiple := castIdealMultiple (S := S) (coefficientPowerModPrime prime integralSeries n)
    change S.subtype (_ - _) ∈ multipleSubgroup S ℓ at multiple
    rw [map_sub, castPower, castFrobenius] at multiple
    exact multiple
  have twistCongruence (n : ℕ) :
      twistCoeff n - frobeniusCoeff n ∈ multipleSubgroup S ℓ := by
    by_cases divides : ℓ ∣ n
    · simpa only [twistCoeff, frobeniusCoeff, divides, ite_true] using
        cyclotomic_frobenius_congruence prime generatorAction (integral (n / ℓ))
    · simp [twistCoeff, frobeniusCoeff, divides]
  have powered := shiftedExpansionPower expansion ℓ
  have dilated := twisted.hecke_action_none prime.pos
  refine ⟨ℓ * A, fun n => powerCoeff n - twistCoeff n, fun n => ?_,
    powered.1.sub dilated.1, fun τ => ?_⟩
  · have difference := (multipleSubgroup S ℓ).sub_mem (powerCongruence n) (twistCongruence n)
    convert difference using 1
    ring
  · change HasSum (fun n => (powerCoeff n - twistCoeff n) * Function.Periodic.qParam p τ ^ n) _
    simpa only [sub_mul, mul_sub] using (powered.2 τ).sub (dilated.2 τ)

end ShiftedQSeriesFrobeniusTeaching
