import RationalAbc.LocalEstimate.EulerCongruence
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.Tactic.FieldSimp

/-!
# The Artin–Hasse coefficients are p-adically integral

Project 11, P.M05734. Reading of Alpöge–Anonymous–Claude.
Define the coefficients of F recursively over the p-adic numbers by
X F′ = F · (X + X^p + X^(p²) + …), with constant term one.
Each assertion only uses a finite truncation.

Uniqueness gives F(X)^p ≡ F(X^p) exp(pX) at each precision. The positive
degree terms of exp(pX) are divisible by p over the p-adic integers.
Apply the congruence B(X)^p ≡ B(X^p) modulo p to the integral prefix B.
Comparing the next coefficient and cancelling p in the p-adic field
then supplies the next integral coefficient.
-/

noncomputable section

namespace RationalAbcReading.LocalGeometry

-- Project 11 · P.M05734
section
namespace LinearSystems.Coordinates.WittCoordinates.ArtinHasse
open Polynomial

variable {p : ℕ} [hp : Fact p.Prime]

variable (p) in
def pPowerCoeff (m : ℕ) : ℚ_[p] := (pPowerSum p (fun _ => (1 : ℚ_[p])) m).coeff m

variable (p) in
def artinHasseCoeff : ℕ → ℚ_[p]
  | 0 => 1
  | n + 1 => (∑ i : Fin (n + 1), artinHasseCoeff i * pPowerCoeff p (n + 1 - i)) / (n + 1)
decreasing_by exact i.2

theorem artinHasseCoeff_zero : artinHasseCoeff p 0 = 1 := by rw [artinHasseCoeff]

theorem pPowerCoeff_zero : pPowerCoeff p 0 = 0 := constant_pPowerSum hp.out.ne_zero _ _

theorem pPowerCoeff_one : pPowerCoeff p 1 = 1 := by simp [pPowerCoeff, pPowerSum]

theorem artinHasseCoeff_one : artinHasseCoeff p 1 = 1 := by
  rw [artinHasseCoeff]
  simp [artinHasseCoeff_zero, pPowerCoeff_one]

theorem coeff_pPowerSum {m J : ℕ} (h : m < p ^ J) : (pPowerSum p (fun _ => (1 : ℚ_[p])) J).coeff m = pPowerCoeff p m := by
  have := X_pow_dvd_iff.1 (pPowerSum_congr (N := m + 1) hp.out.ne_zero (fun _ => (1 : ℚ_[p])) h
    (Nat.lt_pow_self hp.out.one_lt)) m (Nat.lt_succ_self m)
  rwa [coeff_sub, sub_eq_zero] at this

theorem artinHasse_recurrence (m : ℕ) : m * artinHasseCoeff p m = ∑ i ∈ Finset.range (m + 1), artinHasseCoeff p i * pPowerCoeff p (m - i) := by
  rw [Finset.sum_range_succ, Nat.sub_self, pPowerCoeff_zero, mul_zero, add_zero]
  cases m with
  | zero => simp
  | succ n =>
    rw [artinHasseCoeff, Finset.sum_range (fun i => artinHasseCoeff p i * pPowerCoeff p (n + 1 - i))]
    push_cast
    exact mul_div_cancel₀ _ (by exact_mod_cast Nat.succ_ne_zero n)

theorem artinHasse_congruence {N J : ℕ} (h : N ≤ p ^ J) : EulerCongruence N (partialSeries (artinHasseCoeff p) N) (pPowerSum p (fun _ => 1) J) := by
  refine of_coeff_recurrence fun m hm => ?_
  rw [artinHasse_recurrence, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j => artinHasseCoeff p i * (pPowerSum p (fun _ => (1 : ℚ_[p])) J).coeff j)]
  exact Finset.sum_congr rfl fun i _ => by rw [coeff_pPowerSum (by omega)]

theorem exponential_congruence (N : ℕ) :
    EulerCongruence N (partialSeries (fun i => (p : ℚ_[p]) ^ i / i.factorial) N) ((p : ℚ_[p][X]) * X) := by
  refine of_coeff_recurrence fun m _ => ?_
  cases m with
  | zero => simp
  | succ m =>
    rw [Finset.sum_eq_single (m, 1)]
    · have h1 : (m.factorial : ℚ_[p]) ≠ 0 := by exact_mod_cast m.factorial_ne_zero
      have h2 : (m : ℚ_[p]) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero m
      simp only [Nat.factorial_succ, coeff_natCast_mul, coeff_X_one]
      push_cast
      field_simp
      ring
    · rintro ⟨i, j⟩ hij hDifferent
      have h1 := Finset.HasAntidiagonal.mem_antidiagonal.1 hij
      have h2 : 1 ≠ j := by
        rintro rfl
        exact hDifferent (by simp at h1 ⊢; omega)
      simp [coeff_natCast_mul, coeff_X, h2]
    · simp

theorem factorial_ratio_integral (n : ℕ) :
    ∃ e : ℤ_[p], (e : ℚ_[p]) = (p : ℚ_[p]) ^ n / (n + 1).factorial := by
  refine ⟨⟨_, ?_⟩, rfl⟩
  have h1 : ((n + 1).factorial : ℚ_[p]) ≠ 0 := by exact_mod_cast (n + 1).factorial_ne_zero
  have h2 : (p : ℚ_[p]) ≠ 0 := by exact_mod_cast hp.out.ne_zero
  have h3 := padicValNat_factorial_lt_of_ne_zero p (Nat.succ_ne_zero n)
  rw [Padic.norm_le_one_iff_val_nonneg, div_eq_mul_inv, Padic.valuation_mul (pow_ne_zero n h2) (inv_ne_zero h1),
    Padic.valuation_pow, Padic.valuation_inv, Padic.valuation_p, Padic.valuation_natCast]
  simp only [Nat.succ_eq_add_one] at h3
  omega

theorem exponential_eq_one_add (N : ℕ) : ∃ E : ℤ_[p][X],
    partialSeries (fun i => (p : ℚ_[p]) ^ i / i.factorial) (N + 1) = 1 + p * E.map (algebraMap ℤ_[p] ℚ_[p]) := by
  induction N with
  | zero => exact ⟨0, by simp [partialSeries]⟩
  | succ N ih =>
    obtain ⟨E, hE⟩ := ih
    obtain ⟨e, he⟩ := factorial_ratio_integral (p := p) N
    refine ⟨E + C e * X ^ (N + 1), ?_⟩
    have h1 : (p : ℚ_[p]) ^ (N + 1) / (N + 1).factorial = p * e := by rw [he]; ring
    rw [partialSeries_succ, hE, h1]
    simp only [Polynomial.map_add, Polynomial.map_mul, map_C, Polynomial.map_pow, map_X, map_mul, map_natCast,
      PadicInt.algebraMap_apply]
    ring

theorem artinHasse_pth_power (N : ℕ) : X ^ (N + 1) ∣ partialSeries (artinHasseCoeff p) (N + 1) ^ p -
    expand ℚ_[p] p (partialSeries (artinHasseCoeff p) (N + 1)) * partialSeries (fun i => (p : ℚ_[p]) ^ i / i.factorial) (N + 1) := by
  have hN : N + 1 ≤ p ^ N := Nat.lt_pow_self hp.out.one_lt
  have hN' : N + 1 ≤ p ^ (N + 1) := (Nat.lt_pow_self hp.out.one_lt).le
  have h1 := (artinHasse_congruence hN').pow p
  have h2 := ((artinHasse_congruence hN).comp 1 hp.out.ne_zero).mul (exponential_congruence (p := p) (N + 1))
  have e : (p : ℚ_[p][X]) * (pPowerSum p (fun _ => (1 : ℚ_[p])) N).comp (C 1 * X ^ p) + (p : ℚ_[p][X]) * X =
      (p : ℚ_[p][X]) * pPowerSum p (fun _ => (1 : ℚ_[p])) (N + 1) := by
    simp only [pPowerSum, Finset.sum_range_succ', sum_comp, map_one, one_mul, pow_comp, X_comp, ← pow_mul, ← pow_succ',
      pow_zero, pow_one, mul_add]
  rw [e, map_one, one_mul, ← expand_eq_comp_X_pow] at h2
  refine h1.unique_mod h2 ?_ ?_
  · rw [← constantCoeff_apply, map_pow, constantCoeff_apply]
    simp [coeff_expand hp.out.pos, coeff_partialSeries, artinHasseCoeff_zero]
  · rw [coeff_natCast_mul, constant_pPowerSum hp.out.ne_zero, mul_zero]

theorem pth_power_eq_expand_add (B : ℤ_[p][X]) : ∃ D : ℤ_[p][X], B ^ p = expand ℤ_[p] p B + p * D := by
  have h : C (p : ℤ_[p]) ∣ B ^ p - expand ℤ_[p] p B := by
    refine (C_dvd_iff_dvd_coeff _ _).2 fun i => ?_
    rw [← Ideal.mem_span_singleton, ← PadicInt.maximalIdeal_eq_span_p, ← PadicInt.ker_toZMod, RingHom.mem_ker,
      ← coeff_map, Polynomial.map_sub, Polynomial.map_pow, map_expand, ZMod.expand_card, sub_self, coeff_zero]
  obtain ⟨D, hD⟩ := h
  exact ⟨D, by rw [← map_natCast C, ← hD]; ring⟩

theorem integral_succ (n : ℕ) (b : ℕ → ℤ_[p]) (hb : ∀ i < n + 1, (b i : ℚ_[p]) = artinHasseCoeff p i) :
    ∃ c : ℤ_[p], (c : ℚ_[p]) = artinHasseCoeff p (n + 1) := by
  obtain ⟨E, hE⟩ := exponential_eq_one_add (p := p) (n + 1)
  obtain ⟨D, hD⟩ := pth_power_eq_expand_add (partialSeries b (n + 1))
  set B : ℚ_[p][X] := partialSeries (artinHasseCoeff p) (n + 1) with hB
  have hPartial : (partialSeries b (n + 1)).map (algebraMap ℤ_[p] ℚ_[p]) = B := by
    rw [map_partialSeries]
    exact Finset.sum_congr rfl fun i hi => by
      simp only [PadicInt.algebraMap_apply, hb i (Finset.mem_range.1 hi)]
  have hD' : B ^ p = expand ℚ_[p] p B + p * D.map (algebraMap ℤ_[p] ℚ_[p]) := by
    have := congrArg (Polynomial.map (algebraMap ℤ_[p] ℚ_[p])) hD
    simpa only [Polynomial.map_pow, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_natCast, map_expand,
      hPartial] using this
  set a := artinHasseCoeff p (n + 1)
  have h1 : X ^ (n + 2) ∣ (B + C a * X ^ (n + 1)) ^ p - (B ^ p + (p : ℚ_[p][X]) * (C a * X ^ (n + 1))) := by
    obtain ⟨k, hk⟩ := powAddExpansion B (C a * X ^ (n + 1)) p
    obtain ⟨B', hB'⟩ : X ∣ B ^ (p - 1) - 1 := by
      rw [X_dvd_iff, coeff_sub, ← constantCoeff_apply, map_pow, constantCoeff_apply, hB,
        coeff_partialSeries _ (Nat.succ_pos n), artinHasseCoeff_zero, one_pow, coeff_one_zero, sub_self]
    refine ⟨(p : ℚ_[p][X]) * B' * C a + k * C a ^ 2 * X ^ n, ?_⟩
    rw [hk]
    linear_combination ((p : ℚ_[p][X]) * C a * X ^ (n + 1)) * hB'
  have h2 : X ^ (n + 2) ∣ expand ℚ_[p] p (C a * X ^ (n + 1)) := by
    rw [map_mul, map_pow, expand_X, ← pow_mul]
    exact Dvd.dvd.mul_left (pow_dvd_pow X (by have := hp.out.two_le; nlinarith)) _
  have h3 := artinHasse_pth_power (p := p) (n + 1)
  rw [hE, partialSeries_succ, map_add, ← hB] at h3
  have h4 : X ^ (n + 2) ∣ (p : ℚ_[p][X]) * (C a * X ^ (n + 1) -
      (expand ℤ_[p] p (partialSeries b (n + 1)) * E - D).map (algebraMap ℤ_[p] ℚ_[p])) := by
    convert dvd_add (dvd_sub h3 h1)
      (h2.mul_right (1 + (p : ℚ_[p][X]) * E.map (algebraMap ℤ_[p] ℚ_[p]))) using 1
    rw [Polynomial.map_sub, Polynomial.map_mul, map_expand, hPartial, hD']
    ring
  have h5 := X_pow_dvd_iff.1 h4 (n + 1) (Nat.lt_succ_self _)
  rw [coeff_natCast_mul, coeff_sub, coeff_map, coeff_C_mul, coeff_X_pow_self, mul_one, mul_eq_zero] at h5
  refine ⟨_, (sub_eq_zero.1 (h5.resolve_left ?_)).symm⟩
  exact_mod_cast hp.out.ne_zero

theorem artinHasseCoeff_integral (n : ℕ) : ∃ c : ℤ_[p], (c : ℚ_[p]) = artinHasseCoeff p n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => exact ⟨1, by simp [artinHasseCoeff_zero]⟩
    | succ n =>
      choose! b hb using ih
      exact integral_succ n b hb

variable (p) in
theorem exists_integral_series : ∃ b : ℕ → ℤ_[p], b 0 = 1 ∧ b 1 = 1 ∧
    ∀ J : ℕ, EulerCongruence (p ^ J) (partialSeries b (p ^ J)) (pPowerSum p (fun _ => 1) J) := by
  choose b hb using artinHasseCoeff_integral (p := p)
  refine ⟨b, Subtype.ext ((hb 0).trans artinHasseCoeff_zero), Subtype.ext ((hb 1).trans artinHasseCoeff_one), fun J => ?_⟩
  refine EulerCongruence.of_map_injective (algebraMap ℤ_[p] ℚ_[p]) Subtype.val_injective ?_
  simpa only [map_partialSeries, map_pPowerSum, map_one, PadicInt.algebraMap_apply, hb] using artinHasse_congruence (le_refl (p ^ J))

end LinearSystems.Coordinates.WittCoordinates.ArtinHasse
end

end RationalAbcReading.LocalGeometry
