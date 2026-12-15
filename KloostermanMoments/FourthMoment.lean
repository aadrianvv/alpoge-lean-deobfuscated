-- Project 04 · P.M78138 · lines 42–54 · adapted
module

public import ReciprocalSumQuadruples
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Kloosterman fourth moment by pair correlations

First group the two ordinary factors into one ordered pair and the two
conjugate factors into another. The product of their phases is governed
by two differences: the pair sums and the pair reciprocal sums.
Orthogonality in the two frequency variables kills every term except
those with both differences zero. Each surviving quadruple contributes
`n^2`.

Source: P.M78138:42–54. The Kloosterman definition is P.M18736:9–10;
the matching-count bound is the merged P.M96949 teaching proof.
-/

open Finset
open scoped BigOperators

namespace KloostermanMomentTeaching

open ReciprocalSumTeaching

noncomputable def kloostermanValue (n : ℕ) [NeZero n] (a b : ZMod n) : ℂ :=
  ∑ x : (ZMod n)ˣ, ZMod.stdAddChar (a * (x : ZMod n) + b * ((x⁻¹ : (ZMod n)ˣ) : ZMod n))

private theorem fourthPowerAsPairCorrelation {A : Type*} [Fintype A] (f : A → ℂ) :
    ((‖∑ x, f x‖ ^ 4 : ℝ) : ℂ) =
      ∑ u : A × A, ∑ v : A × A,
        (f u.1 * f u.2) * (starRingEnd ℂ) (f v.1 * f v.2) := by
  let s := ∑ x, f x
  have fourth : ((‖s‖ ^ 4 : ℝ) : ℂ) =
      (s * s) * ((starRingEnd ℂ) s * (starRingEnd ℂ) s) := by
    have normSquare : s * (starRingEnd ℂ) s = ((‖s‖ : ℝ) : ℂ) ^ 2 := Complex.mul_conj' s
    calc
      _ = ((((‖s‖ : ℝ) : ℂ) ^ 2)) ^ 2 := by push_cast; ring
      _ = (s * (starRingEnd ℂ) s) ^ 2 := by rw [normSquare]
      _ = _ := by ring
  have pairs : (∑ u : A × A, f u.1 * f u.2) = s * s := by
    rw [Fintype.sum_prod_type, ← Finset.sum_mul_sum]
  have conjugatePairs : (∑ v : A × A, (starRingEnd ℂ) (f v.1 * f v.2)) =
      (starRingEnd ℂ) s * (starRingEnd ℂ) s := by
    rw [← map_sum, pairs, map_mul]
  rw [← Finset.sum_mul_sum, pairs, conjugatePairs]
  exact fourth

private abbrev UnitsAt (n : ℕ) := (ZMod n)ˣ

private def sumGap {n : ℕ} (x : UnitsAt n × UnitsAt n × UnitsAt n × UnitsAt n) : ZMod n :=
  ((x.1 : ZMod n) + x.2.1) - (x.2.2.1 + x.2.2.2)

private def reciprocalGap {n : ℕ} (x : UnitsAt n × UnitsAt n × UnitsAt n × UnitsAt n) : ZMod n :=
  ((↑(x.1⁻¹) : ZMod n) + ↑x.2.1⁻¹) - (↑x.2.2.1⁻¹ + ↑x.2.2.2⁻¹)

private theorem fourthPowerExpansion (n : ℕ) [NeZero n] (a b : ZMod n) :
    ((‖kloostermanValue n a b‖ ^ 4 : ℝ) : ℂ) =
      ∑ x : UnitsAt n × UnitsAt n × UnitsAt n × UnitsAt n,
        ZMod.stdAddChar (a * sumGap x) * ZMod.stdAddChar (b * reciprocalGap x) := by
  let f (x : UnitsAt n) : ℂ :=
    ZMod.stdAddChar (a * (x : ZMod n) + b * ((x⁻¹ : (ZMod n)ˣ) : ZMod n))
  let term (x : (UnitsAt n × UnitsAt n) × (UnitsAt n × UnitsAt n)) : ℂ :=
    (f x.1.1 * f x.1.2) * (starRingEnd ℂ) (f x.2.1 * f x.2.2)
  calc
    _ = ∑ u : UnitsAt n × UnitsAt n, ∑ v : UnitsAt n × UnitsAt n, term (u, v) :=
      fourthPowerAsPairCorrelation f
    _ = ∑ x, term x := (Fintype.sum_prod_type term).symm
    _ = _ := by
      refine Fintype.sum_equiv (Equiv.prodAssoc (UnitsAt n) (UnitsAt n) (UnitsAt n × UnitsAt n))
        _ _ ?_
      rintro ⟨⟨u, v⟩, ⟨s, t⟩⟩
      simp only [term, f, Equiv.prodAssoc_apply, sumGap, reciprocalGap]
      rw [← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul,
        ← AddChar.map_neg_eq_conj, ← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul]
      congr 1
      ring

/-- Each of the two sums is a character sum on the whole residue ring.
It survives just when the corresponding pair difference vanishes. -/
private theorem twoFrequencyOrthogonality (n : ℕ) [NeZero n] (s t : ZMod n) :
    ∑ a : ZMod n, ∑ b : ZMod n, ZMod.stdAddChar (a * s) * ZMod.stdAddChar (b * t) =
      if s = 0 ∧ t = 0 then (n : ℂ) ^ 2 else 0 := by
  simp_rw [← Finset.sum_mul_sum, AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar n), ZMod.card]
  split_ifs <;> simp_all [sq]

/-- The fourth moment counts exactly the pairs with both discrepancies zero. -/
theorem kloostermanFourthMoment (n : ℕ) [NeZero n] :
    ∑ a : ZMod n, ∑ b : ZMod n, ‖kloostermanValue n a b‖ ^ 4 =
      (n : ℝ) ^ 2 * (equalSumReciprocalSumQuadruples (ZMod n)).card := by
  apply Complex.ofReal_injective
  push_cast
  simp only [← Complex.ofReal_pow, fourthPowerExpansion]
  conv_lhs => enter [2, a]; rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  simp_rw [twoFrequencyOrthogonality]
  rw [equalSumReciprocalSumQuadruples, Finset.card_filter, Nat.cast_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [sumGap, reciprocalGap, sub_eq_zero]
  split_ifs <;> simp_all

/-- Immediate handoff to the counting proof: the prime-modulus total
fourth moment is at most `3 p^2 (p-1)^2`. This is not a pointwise bound. -/
theorem primeFourthMomentBound (p : ℕ) [Fact p.Prime] :
    ∑ a : ZMod p, ∑ b : ZMod p, ‖kloostermanValue p a b‖ ^ 4 ≤
      (p : ℝ) ^ 2 * (3 * ((p - 1 : ℕ) : ℝ) ^ 2) := by
  have counting := cardEqualSumReciprocalSumLe (ZMod p)
  rw [ZMod.card] at counting
  have realCounting : ((equalSumReciprocalSumQuadruples (ZMod p)).card : ℝ) ≤
      3 * ((p - 1 : ℕ) : ℝ) ^ 2 := by exact_mod_cast counting
  rw [kloostermanFourthMoment]
  exact mul_le_mul_of_nonneg_left realCounting (sq_nonneg (p : ℝ))

end KloostermanMomentTeaching
