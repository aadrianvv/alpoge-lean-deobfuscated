module

public import P.ZeroEstimates.F.FrobeniusSharesAndKernelPrimeSums
public import P.Zeta.F.FrobeniusLogDerivativeData
public import Mathlib.Analysis.PSeries
public import Mathlib.Analysis.Normed.Ring.InfiniteSum
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A product majorant for the Frobenius prime-power series

Count each Frobenius share by forgetting the Frobenius condition. Keep one
factor of the prime decay and bound the remaining powers geometrically. The
resulting majorant is a product of two independently summable sequences.
-/

namespace FrobeniusPrimePowerSummabilityTeaching

open NumberField IsDedekindDomain ZetaTheory
open scoped Classical

variable {M : Type} [Field M] [NumberField M] [IsGalois ℚ M]

-- project-zeros · P.M90468 · lines 15–17 · adapted
set_option linter.unusedSectionVars false in
theorem frobeniusShareNonnegative (c : Gal(M/ℚ)) (p : ℕ) :
    0 ≤ ZeroEstimates.frobeniusShare M c p := by
  unfold ZeroEstimates.frobeniusShare
  split_ifs <;> positivity

-- project-zeros · P.M90468 · lines 19–34 · adapted
set_option linter.unusedSectionVars false in
/-- Forgetting the Frobenius condition injects the counted primes into all primes above p. -/
theorem frobeniusShareAtMostOne (c : Gal(M/ℚ)) (p : ℕ) :
    ZeroEstimates.frobeniusShare M c p ≤ 1 := by
  unfold ZeroEstimates.frobeniusShare
  split_ifs
  · let Above := {P : Ideal (𝓞 M) // P ∈ (Ideal.span {(p : ℤ)}).primesOver (𝓞 M)}
    let WithFrobenius := {P : Ideal (𝓞 M) //
      P ∈ (Ideal.span {(p : ℤ)}).primesOver (𝓞 M) ∧ IsArithFrobAt ℤ c P}
    let forgetFrobenius (P : WithFrobenius) : Above := ⟨P.val, P.property.1⟩
    change (Nat.card WithFrobenius : ℝ) / Nat.card Above ≤ 1
    rcases finite_or_infinite Above with finiteAbove | infiniteAbove
    · have forgetInjective : Function.Injective forgetFrobenius := by
        intro a b samePrime
        exact Subtype.ext (congrArg (fun P : Above => P.val) samePrime)
      have countLe : Nat.card WithFrobenius ≤ Nat.card Above :=
        Nat.card_le_card_of_injective forgetFrobenius forgetInjective
      exact div_le_one_of_le₀ (by exact_mod_cast countLe) (by positivity)
    · -- In this branch the denominator is zero by Lean's definition of Nat.card.
      rw [Nat.card_eq_zero_of_infinite (α := Above), Nat.cast_zero, div_zero]
      exact zero_le_one
  · exact zero_le_one

-- project-zeros · P.M90468 · lines 36–51 · adapted
/-- Spending half the gap above 1 absorbs the logarithm without reaching the p-series boundary. -/
theorem summableLogWeight {u : ℝ} (hu : 1 < u) :
    Summable (fun p : ℕ => Real.log p * (p : ℝ) ^ (-u)) := by
  let ε : ℝ := (u - 1) / 2
  have epsilonPositive : 0 < ε := by dsimp [ε]; linarith
  have belowMinusOne : ε - u < -1 := by dsimp [ε]; linarith
  have summableComparison : Summable (fun p : ℕ => (p : ℝ) ^ (ε - u) / ε) :=
    (Real.summable_nat_rpow.mpr belowMinusOne).div_const ε
  refine Summable.of_nonneg_of_le
    (fun p => mul_nonneg (Real.log_natCast_nonneg p) (Real.rpow_nonneg p.cast_nonneg _))
    (fun p => ?_) summableComparison
  rcases Nat.eq_zero_or_pos p with rfl | pPositive
  · simp only [Nat.cast_zero, Real.log_zero, zero_mul]
    exact div_nonneg (Real.rpow_nonneg le_rfl _) epsilonPositive.le
  · have castPositive : (0 : ℝ) < p := Nat.cast_pos.mpr pPositive
    calc
      Real.log p * (p : ℝ) ^ (-u)
        ≤ (p : ℝ) ^ ε / ε * (p : ℝ) ^ (-u) :=
          mul_le_mul_of_nonneg_right
            (Real.log_le_rpow_div castPositive.le epsilonPositive) (Real.rpow_nonneg castPositive.le _)
      _ = (p : ℝ) ^ (ε - u) / ε := by
        rw [Real.rpow_sub castPositive, Real.rpow_neg castPositive.le]
        ring

-- project-zeros · P.M90468 · lines 53–66 · adapted
/-- Keep the first factor of p^(-u), then bound each of the other j-1 factors by one half. -/
theorem primePowerDecay {p : ℕ} (pGeTwo : 2 ≤ p) {u : ℝ} (uGeOne : 1 ≤ u)
    {j : ℕ} (jPositive : 1 ≤ j) :
    (p : ℝ) ^ (-((j : ℝ) * u)) ≤ 2 * (p : ℝ) ^ (-u) * (1 / 2 : ℝ) ^ j := by
  have castGeTwo : (2 : ℝ) ≤ p := by exact_mod_cast pGeTwo
  have castPositive : 0 < (p : ℝ) := by linarith
  have firstFactorLeHalf : (p : ℝ) ^ (-u) ≤ 1 / 2 := by
    calc
      (p : ℝ) ^ (-u) ≤ (p : ℝ) ^ (-1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith) (neg_le_neg uGeOne)
      _ = (p : ℝ)⁻¹ := Real.rpow_neg_one _
      _ ≤ 1 / 2 := by rw [one_div]; exact inv_anti₀ two_pos castGeTwo
  have factorNonnegative : 0 ≤ (p : ℝ) ^ (-u) := Real.rpow_nonneg castPositive.le _
  rw [show -((j : ℝ) * u) = -u * j by ring, Real.rpow_mul castPositive.le, Real.rpow_natCast]
  cases j with
  | zero => omega
  | succ k =>
    calc
      ((p : ℝ) ^ (-u)) ^ (k + 1) = (p : ℝ) ^ (-u) * ((p : ℝ) ^ (-u)) ^ k :=
        pow_succ' _ _
      _ ≤ (p : ℝ) ^ (-u) * (1 / 2 : ℝ) ^ k :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ factorNonnegative firstFactorLeHalf k)
          factorNonnegative
      _ = 2 * (p : ℝ) ^ (-u) * (1 / 2 : ℝ) ^ (k + 1) := by ring

-- project-zeros · P.M90468 · lines 88–99 · adapted
private noncomputable def powerFibreWeight (target : Gal(M/ℚ)) (p j : ℕ) : ℝ :=
  ∑ c ∈ Finset.univ.filter (fun c : Gal(M/ℚ) => c ^ j = target),
    ZeroEstimates.frobeniusShare M c p

private theorem powerFibreWeightBounds (target : Gal(M/ℚ)) (p j : ℕ) :
    0 ≤ powerFibreWeight target p j ∧
      powerFibreWeight target p j ≤ (Fintype.card Gal(M/ℚ) : ℝ) := by
  unfold powerFibreWeight
  constructor
  · exact Finset.sum_nonneg fun c _ => frobeniusShareNonnegative c p
  · calc
      (∑ c ∈ Finset.univ.filter (fun c : Gal(M/ℚ) => c ^ j = target),
          ZeroEstimates.frobeniusShare M c p)
        ≤ ∑ c ∈ Finset.univ.filter (fun c : Gal(M/ℚ) => c ^ j = target), (1 : ℝ) :=
          Finset.sum_le_sum fun c _ => frobeniusShareAtMostOne c p
      _ ≤ (Fintype.card Gal(M/ℚ) : ℝ) := by
        rw [Finset.sum_const, nsmul_eq_mul, mul_one]
        exact_mod_cast (Finset.card_filter_le _ _).trans Finset.card_univ.le

-- project-zeros · P.M90468 · lines 73–80 · adapted
private noncomputable def primeMajorant (groupSize : ℕ) (u : ℝ) (p : ℕ) : ℝ :=
  2 * (groupSize : ℝ) * (Real.log p * (p : ℝ) ^ (-u))

private theorem primeMajorantNonnegative (groupSize : ℕ) (u : ℝ) (p : ℕ) :
    0 ≤ primeMajorant groupSize u p := by
  unfold primeMajorant
  exact mul_nonneg (by positivity)
    (mul_nonneg (Real.log_natCast_nonneg p) (Real.rpow_nonneg p.cast_nonneg _))

private noncomputable def productMajorant (groupSize : ℕ) (u : ℝ) (pj : ℕ × ℕ) : ℝ :=
  primeMajorant groupSize u pj.1 * (1 / 2 : ℝ) ^ pj.2

private theorem summableProductMajorant (groupSize : ℕ) {u : ℝ} (hu : 1 < u) :
    Summable (productMajorant groupSize u) :=
  Summable.mul_of_nonneg ((summableLogWeight hu).mul_left (2 * (groupSize : ℝ)))
    (summable_geometric_of_lt_one (by norm_num) (by norm_num))
    (primeMajorantNonnegative groupSize u) (fun j => by positivity)

-- project-zeros · P.M90468 · lines 81–110 · adapted
private theorem normTermLeProductMajorant (target : Gal(M/ℚ)) {s : ℂ} (hs : 1 < s.re)
    (p j : ℕ) :
    ‖frobeniusPowerTerm (ZeroEstimates.frobeniusShare M) target s (p, j)‖ ≤
      productMajorant (Fintype.card Gal(M/ℚ)) s.re (p, j) := by
  -- Open the data definition by definitional equality, without its generated equation theorem.
  change ‖(if p.Prime ∧ 1 ≤ j then
      ((Real.log p * powerFibreWeight target p j : ℝ) : ℂ) *
        (p : ℂ) ^ (-((j : ℂ) * s)) else 0)‖ ≤ _
  split_ifs with support
  · have logNonnegative : 0 ≤ Real.log p := Real.log_natCast_nonneg p
    have fibreBounds := powerFibreWeightBounds target p j
    have primePowBound := primePowerDecay support.1.two_le hs.le support.2
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (mul_nonneg logNonnegative fibreBounds.1),
      Complex.norm_natCast_cpow_of_pos support.1.pos,
      show (-((j : ℂ) * s)).re = -((j : ℝ) * s.re) by simp]
    calc
      Real.log p * powerFibreWeight target p j * (p : ℝ) ^ (-((j : ℝ) * s.re))
        ≤ Real.log p * (Fintype.card Gal(M/ℚ) : ℝ) *
            (2 * (p : ℝ) ^ (-s.re) * (1 / 2 : ℝ) ^ j) :=
          mul_le_mul (mul_le_mul_of_nonneg_left fibreBounds.2 logNonnegative) primePowBound
            (Real.rpow_nonneg p.cast_nonneg _) (by positivity)
      _ = productMajorant (Fintype.card Gal(M/ℚ)) s.re (p, j) := by
        simp only [productMajorant, primeMajorant]
        ring
  · rw [norm_zero]
    exact mul_nonneg (primeMajorantNonnegative _ _ _) (by positivity)

-- project-zeros · P.M90468 · lines 70–110 · adapted
/-- Absolute summability follows by comparison with the separable prime/exponent majorant. -/
theorem summableFrobeniusPrimePowers (target : Gal(M/ℚ)) {s : ℂ} (hs : 1 < s.re) :
    Summable (frobeniusPowerTerm (ZeroEstimates.frobeniusShare M) target s) := by
  refine Summable.of_norm_bounded (summableProductMajorant (Fintype.card Gal(M/ℚ)) hs) ?_
  rintro ⟨p, j⟩
  exact normTermLeProductMajorant target hs p j

end FrobeniusPrimePowerSummabilityTeaching
