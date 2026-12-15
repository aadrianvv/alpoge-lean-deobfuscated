import RationalAbc.PairLimit

/-!
# A first moment from finite dimensions

For a filtration with integer jumps, each unit interval contributes
one step value to the integral for the first moment. There are R
intervals on the nonpositive side, where the integral subtracts the
total value. The resulting finite sum telescopes when these steps
measure successive increments of a space of sections.

Reading edition of Alpöge–Anonymous–Claude, project 11.
-/

open MeasureTheory RationalAbcReading.LocalGeometry.LinearSystems
open RationalAbcReading.LocalGeometry.LinearSystems.LatticeFiltration
noncomputable section

namespace RationalAbcReading.Preliminary.Exchange.ProjectiveInterpolation

variable {L : Type} [CompleteValuedLattice L] {R : ℕ} {x : LatticeFiltration L}

-- Project 11 · P.M57948 · lines 16–22
theorem IntegralLevels.bounded (h : IntegralLevels x R) : BoundedLevels x R where
  low a ha := top_unique (h.2.1.ge.trans (x.anti ha))
  high a ha := by
    have : (R : ℤ) + 1 ≤ ⌈a⌉ := Int.lt_ceil.2 (by exact_mod_cast ha)
    rw [h.1 a]
    exact bot_unique ((x.anti (by exact_mod_cast this)).trans h.2.2.le)

-- Project 11 · P.M57948 · lines 81–112
-- Project 11 · P.M19127 · lines 105–107
/-- Use the signed grid integral at mesh one, then reverse the index
so that offset zero starts at the highest possible jump. -/
theorem IntegralLevels.firstMoment_sum (h : IntegralLevels x R) :
    x.firstMoment + R * totalValue L =
      ∑ i ∈ Finset.range (2 * R), val (x.step (R - i)) := by
  let g := fun a : ℝ => val (x.step a) - if a ≤ 0 then totalValue L else 0
  have step : ∀ a, g a = g (1 * ⌈a / 1⌉) := by
    intro a
    have same : (⌈a⌉ : ℝ) ≤ 0 ↔ a ≤ 0 := by rw [Int.cast_nonpos, Int.ceil_nonpos]
    simp only [g, div_one, one_mul, same, ← h.1 a]
  have low : ∀ a ≤ -(R * (1 : ℝ)), g a = 0 := by
    intro a ha
    rw [mul_one] at ha
    simp only [g, h.bounded.low a ha, ite_eq_left (ha.trans (neg_nonpos.2 (Nat.cast_nonneg R))),
      totalValue, sub_self]
  have high : ∀ a > R * (1 : ℝ), g a = 0 := by
    intro a ha
    rw [mul_one] at ha
    simp only [g, h.bounded.high a ha, CompleteValuedLattice.val_bot,
      ite_eq_right (not_le_of_gt (lt_of_le_of_lt (Nat.cast_nonneg R) ha)), sub_zero]
  have moment : x.firstMoment =
      ∑ i ∈ Finset.Ioc (-(R : ℤ)) R, (val (x.step i) - if (i : ℝ) ≤ 0 then totalValue L else 0) := by
    rw [firstMoment_eq_integral_steps]
    simpa only [g, mul_one, one_mul] using integral_grid_steps (r := R) one_pos step low high
  have count : (∑ i ∈ Finset.Ioc (-(R : ℤ)) R, if (i : ℝ) ≤ 0 then totalValue L else 0) =
      R * totalValue L := by
    have nonpos : (Finset.Ioc (-(R : ℤ)) R).filter (fun i : ℤ => (i : ℝ) ≤ 0) =
        Finset.Ioc (-(R : ℤ)) 0 := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_Ioc, Int.cast_nonpos]
      omega
    rw [← Finset.sum_filter, nonpos, Finset.sum_const, Int.card_Ioc, zero_sub, neg_neg,
      Int.toNat_natCast, nsmul_eq_mul]
  rw [moment, Finset.sum_sub_distrib, count, sub_add_cancel]
  symm
  apply Finset.sum_nbij' (fun i : ℕ => (R : ℤ) - i) (fun a : ℤ => ((R : ℤ) - a).toNat)
  · intro i hi
    simp only [Finset.mem_range, Finset.mem_Ioc] at *
    omega
  · intro a ha
    simp only [Finset.mem_range, Finset.mem_Ioc] at *
    omega
  · intro i _
    omega
  · intro a ha
    simp only [Finset.mem_Ioc] at ha
    omega
  · intro i _
    simp

-- Project 11 · P.M07097 · lines 46–50
theorem moment_of_dimensions (h : IntegralLevels x R) (d : ℕ → ℝ) (zero : d 0 = 0)
    (jump : ∀ j : ℕ, val (x.step (R - j)) = d (j + 1) - d j) :
    x.firstMoment + R * totalValue L = d (2 * R) := by
  simp only [h.firstMoment_sum, jump, Finset.sum_range_sub, zero, sub_zero]

-- Project 11 · P.M49581 · lines 104–105
-- Project 11 · P.M07097 · lines 51–55
/-- The Hermite count is needed only at length twice the total radius.
Its radius terms cancel the nonpositive part of the output moment. -/
theorem moment_of_hermite {k : ℕ} (z : Fin k → LatticeFiltration L) (r : Fin k → ℕ)
    (h : IntegralLevels x (∑ v, r v)) (d : ℕ → ℝ) (zero : d 0 = 0)
    (jump : ∀ j : ℕ, val (x.step ((↑(∑ v, r v) : ℝ) - j)) = d (j + 1) - d j)
    (hermite : d (2 * ∑ v, r v) = ∑ v, ((z v).firstMoment + r v * totalValue L)) :
    x.firstMoment = ∑ v, (z v).firstMoment := by
  have eq := (moment_of_dimensions h d zero jump).trans hermite
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Nat.cast_sum] at eq
  exact add_right_cancel eq

end RationalAbcReading.Preliminary.Exchange.ProjectiveInterpolation
