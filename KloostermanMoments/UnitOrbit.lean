-- Project 06 · P.M88689 · lines 11–65 · adapted
module

public import FourthMoment
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Pointwise fourth powers from the unit orbit

For a fixed product `t`, reindexing the sum shows that all the frequency
pairs `(u, u⁻¹t)`, with `u` a unit, give the same Kloosterman value.
The first coordinate makes the pairs distinct. Their contribution is
therefore the number of units times a single fourth power; all other
contributions to the total fourth moment are nonnegative.

Source: project-04 P.M88689:11–65. The real fourth-root bound at
lines 67–88 is not used.
-/

open scoped BigOperators

namespace KloostermanMomentTeaching

private theorem rescaleCoefficients (n : ℕ) [NeZero n] (u : (ZMod n)ˣ) (a b : ZMod n) :
    kloostermanValue n (u * a) b = kloostermanValue n a (u * b) := by
  unfold kloostermanValue
  refine Fintype.sum_equiv (Equiv.mulLeft u) _ _ fun x => ?_
  congr 1
  simp only [Equiv.coe_mulLeft, mul_inv_rev, Units.val_mul]
  have reciprocalPhase :
      (((u : ZMod n) * b) * (↑(x⁻¹) * ↑(u⁻¹))) = b * (↑(x⁻¹) : ZMod n) := by
    calc
      _ = ((u : ZMod n) * ↑(u⁻¹)) * (b * ↑(x⁻¹)) := by ring
      _ = _ := by rw [Units.mul_inv, one_mul]
  rw [reciprocalPhase]
  ring

private theorem swapCoefficients (n : ℕ) [NeZero n] (a b : ZMod n) :
    kloostermanValue n a b = kloostermanValue n b a := by
  unfold kloostermanValue
  refine Fintype.sum_equiv (Equiv.inv _) _ _ fun x => ?_
  simp only [Equiv.inv_apply, inv_inv]
  rw [add_comm]

private theorem normalizeLeftUnit (n : ℕ) [NeZero n] (u : (ZMod n)ˣ) (b : ZMod n) :
    kloostermanValue n u b = kloostermanValue n 1 ((u : ZMod n) * b) := by
  simpa only [mul_one] using rescaleCoefficients n u 1 b

/-- The nonzero-left product fibre over a field. For any modulus, its
unit-left portion forms this graph; the first coordinate proves injectivity. -/
private def unitProductGraph (n : ℕ) (t : ZMod n) : (ZMod n)ˣ ↪ (ZMod n × ZMod n) where
  toFun u := (u, (↑(u⁻¹) : ZMod n) * t)
  inj' := by
    intro u v equal
    exact Units.val_injective (congrArg Prod.fst equal)

/-- Every distinct point of the orbit contributes the same fourth power. -/
theorem unitOrbitFourthPowerLeMoment (n : ℕ) [NeZero n] (h : (ZMod n)ˣ) (k : ZMod n) :
    (Fintype.card (ZMod n)ˣ : ℝ) * ‖kloostermanValue n h k‖ ^ 4 ≤
      ∑ a : ZMod n, ∑ b : ZMod n, ‖kloostermanValue n a b‖ ^ 4 := by
  let orbit := unitProductGraph n ((h : ZMod n) * k)
  let weight (z : ZMod n × ZMod n) : ℝ := ‖kloostermanValue n z.1 z.2‖ ^ 4
  have sameValue (u : (ZMod n)ˣ) :
      weight (orbit u) = ‖kloostermanValue n h k‖ ^ 4 := by
    change ‖kloostermanValue n u ((↑(u⁻¹) : ZMod n) * ((h : ZMod n) * k))‖ ^ 4 = _
    rw [normalizeLeftUnit n u, ← mul_assoc, Units.mul_inv, one_mul, ← normalizeLeftUnit n h]
  calc
    _ = ∑ u : (ZMod n)ˣ, weight (orbit u) := by
      simp only [sameValue, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    _ = ∑ z ∈ Finset.univ.map orbit, weight z := (Finset.sum_map _ _ _).symm
    _ ≤ ∑ z : ZMod n × ZMod n, weight z :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun z _ _ => by
        dsimp [weight]
        positivity)
    _ = _ := Fintype.sum_prod_type weight

private theorem primeFourthPowerLeOfLeftNe {p : ℕ} [Fact p.Prime]
    {h : ZMod p} (hh : h ≠ 0) (k : ZMod p) :
    ‖kloostermanValue p h k‖ ^ 4 ≤ 3 * (p : ℝ) ^ 3 := by
  have prime : p.Prime := Fact.out
  have cardUnits : (Fintype.card (ZMod p)ˣ : ℝ) = (p : ℝ) - 1 := by
    rw [ZMod.card_units p, Nat.cast_sub prime.one_lt.le, Nat.cast_one]
  have orbit := unitOrbitFourthPowerLeMoment p (Units.mk0 h hh) k
  change (Fintype.card (ZMod p)ˣ : ℝ) * ‖kloostermanValue p h k‖ ^ 4 ≤ _ at orbit
  rw [cardUnits] at orbit
  have moment := primeFourthMomentBound p
  rw [Nat.cast_sub prime.one_lt.le, Nat.cast_one] at moment
  have pPredPos : 0 < (p : ℝ) - 1 := sub_pos.mpr (by exact_mod_cast prime.one_lt)
  have sharper : ‖kloostermanValue p h k‖ ^ 4 ≤ 3 * (p : ℝ) ^ 2 * ((p : ℝ) - 1) := by
    refine le_of_mul_le_mul_left ?_ pPredPos
    calc
      _ ≤ (p : ℝ) ^ 2 * (3 * ((p : ℝ) - 1) ^ 2) := orbit.trans moment
      _ = _ := by ring
  calc
    _ ≤ 3 * (p : ℝ) ^ 2 * ((p : ℝ) - 1) := sharper
    _ ≤ 3 * (p : ℝ) ^ 2 * p :=
      mul_le_mul_of_nonneg_left (sub_le_self _ zero_le_one) (by positivity)
    _ = _ := by ring

/-- The source's fourth-power bound, before taking real fourth roots. -/
theorem primeKloostermanFourthPowerLe {p : ℕ} [Fact p.Prime] {h k : ZMod p}
    (hhk : h ≠ 0 ∨ k ≠ 0) : ‖kloostermanValue p h k‖ ^ 4 ≤ 3 * (p : ℝ) ^ 3 := by
  rcases hhk with hh | hk
  · exact primeFourthPowerLeOfLeftNe hh k
  · rw [swapCoefficients]
    exact primeFourthPowerLeOfLeftNe hk h

end KloostermanMomentTeaching
