import RationalAbc.ProjectiveScoreBounds
import Mathlib.RingTheory.Polynomial.Wronskian

/-!
# Agreement orders from the Wronskian

Write D for the degree of a coprime quotient g/f. At a finite
point v where g − vf vanishes to order r, the determinant of the
pair and its derivative vanishes to order at least r − 1.
The same inequality at infinity uses the degree deficit of the
Wronskian in ambient degree 2D − 2.

When this Wronskian is nonzero, summing bounds the total agreement
order by 2D − 2 plus the number of nodes. These estimates themselves
do not require coprimality.

Reading edition of Alpöge–Anonymous–Claude, project 11, P.M65112.
-/

open Polynomial
noncomputable section

namespace RationalAbcReading.Preliminary.Exchange.ProjectiveScore

variable {k : Type} [Field k]

-- Project 11 · P.M65112 · lines 14–16
theorem wronskian_sub (f g : k[X]) (c : k) : wronskian f (g - C c * f) = wronskian f g := by
  simp only [wronskian, derivative_sub, derivative_mul, derivative_C]
  ring

-- Project 11 · P.M65112 · lines 18–39
/-- In equal degree, cancel the leading term of g without changing
the Wronskian. The strict degree bound then saves a second degree. -/
theorem wronskian_degree {f g : k[X]} (hW : wronskian f g ≠ 0) :
    (wronskian f g).natDegree + 2 ≤ 2 * pairDegree f g := by
  have hlt := natDegree_wronskian_lt_add hW
  have hf := left_le_pairDegree f g
  have hg := right_le_pairDegree f g
  by_cases hfg : f.natDegree = g.natDegree
  swap
  · omega
  have hf0 : f ≠ 0 := fun e => hW (by simp [e])
  have hg0 : g ≠ 0 := fun e => hW (by simp [e])
  have hl : f.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.2 hf0
  set c := g.leadingCoeff / f.leadingCoeff with hc
  have hc0 : c ≠ 0 := div_ne_zero (leadingCoeff_ne_zero.2 hg0) hl
  rw [← wronskian_sub f g c] at hW ⊢
  have hne : g - C c * f ≠ 0 := fun e => hW (by simp [e])
  have degree_bound : (g - C c * f).degree < g.degree := by
    refine degree_sub_lt_left ?_ hg0 ?_
    · rw [degree_C_mul hc0, degree_eq_natDegree hf0, degree_eq_natDegree hg0, hfg]
    · rw [leadingCoeff_mul, leadingCoeff_C, hc, div_mul_cancel₀ _ hl]
  have h₁ := natDegree_lt_natDegree hne degree_bound
  have h₂ := natDegree_wronskian_lt_add hW
  omega

-- Project 11 · P.M65112 · lines 41–61
theorem order_le_wronskian {f g : k[X]} (hW : wronskian f g ≠ 0) (v : OnePoint k) :
    pointOrder v (pairDegree f g) (targetEquation v f g) ≤ pointOrder v (2 * pairDegree f g - 2) (wronskian f g) + 1 := by
  induction v using OnePoint.rec with
  | infty =>
    have hlt := natDegree_wronskian_lt_add hW
    have hg := right_le_pairDegree f g
    have hf := left_le_pairDegree f g
    simp only [pointOrder_infty, targetEquation_infty]
    omega
  | coe v =>
    simp only [pointOrder_coe, targetEquation_coe]
    set q := g - C v * f with hq
    set o := rootMultiplicity v q
    have h₁ : (X - C v) ^ o ∣ q := pow_rootMultiplicity_dvd q v
    have h₂ : (X - C v) ^ (o - 1) ∣ derivative q := pow_sub_one_dvd_derivative_of_pow_dvd h₁
    have h₃ : (X - C v) ^ (o - 1) ∣ q := (pow_dvd_pow _ (Nat.sub_le o 1)).trans h₁
    have h₄ : (X - C v) ^ (o - 1) ∣ wronskian f g := by
      rw [← wronskian_sub f g v, ← hq]
      exact dvd_sub (h₂.mul_left _) (h₃.mul_left _)
    have := (le_rootMultiplicity_iff hW).2 h₄
    omega

-- Project 11 · P.M65112 · lines 63–69
theorem sum_agreement_le {f g : k[X]} (hW : wronskian f g ≠ 0) (N : Finset (OnePoint k)) :
    ∑ v ∈ N, pointOrder v (pairDegree f g) (targetEquation v f g) + 2 ≤ 2 * pairDegree f g + N.card := by
  have degree_bound := wronskian_degree hW
  have h₁ := sum_pointOrder_le hW (D := 2 * pairDegree f g - 2) (by omega) N
  have h₂ := Finset.sum_le_sum fun v (_ : v ∈ N) => order_le_wronskian hW v
  rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one] at h₂
  omega

-- Project 11 · P.M65112 · lines 71–97
/-- A nonzero polynomial g − Xf of degree at most two cannot vanish
at three projective points, counting infinity in degree two. -/
theorem degree_one_fixing_three {f g : k[X]} (hD : pairDegree f g = 1) {N : Finset (OnePoint k)} (h3 : N.card = 3)
    (hfix : ∀ v ∈ N, pointOrder v 1 (targetEquation v f g) ≠ 0) : g = f * X := by
  by_contra hne
  have hq : g - f * X ≠ 0 := sub_ne_zero.2 hne
  have hf := left_le_pairDegree f g
  have hg := right_le_pairDegree f g
  have degree_bound : (g - f * X).natDegree ≤ max g.natDegree (f.natDegree + 1) :=
    (natDegree_sub_le _ _).trans (max_le_max le_rfl (natDegree_mul_le.trans (by simp)))
  have h₁ := sum_pointOrder_le hq (D := 2) (by omega) N
  have h₂ : ∀ v ∈ N, 1 ≤ pointOrder v 2 (g - f * X) := by
    intro v hv
    have hv' := hfix v hv
    induction v using OnePoint.rec with
    | infty =>
      simp only [pointOrder_infty, targetEquation_infty] at hv' ⊢
      omega
    | coe v =>
      simp only [pointOrder_coe, targetEquation_coe] at hv' ⊢
      have root : (g - C v * f).IsRoot v := by
        by_contra hr
        exact hv' (rootMultiplicity_eq_zero hr)
      refine (rootMultiplicity_pos hq).2 ?_
      simpa [mul_comm] using root
  have h₃ := Finset.sum_le_sum h₂
  rw [Finset.sum_const, h3] at h₃
  simp only [smul_eq_mul] at h₃
  omega

end RationalAbcReading.Preliminary.Exchange.ProjectiveScore
