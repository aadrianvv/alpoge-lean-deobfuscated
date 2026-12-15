import RationalAbc.ProjectiveScoreBounds
import Mathlib.Tactic.LinearCombination

/-!
# Two competing rational maps cannot both have positive score

Here is a direct determinant argument for the separation of scores.
If two pairs have different quotients, their nonzero determinant has
degree at most the sum of their degrees. At a point v its order
bounds half the sum of the two local scores. Summing consumes at most
the degree penalties of the two pairs. This recovers the relevant
consequences of the archive's splitting argument without assuming
even weights or constructing a splitting basis.

Reading edition of Alpöge–Anonymous–Claude, project 11.
-/

open Polynomial
noncomputable section

namespace RationalAbcReading.Preliminary.Exchange.ProjectiveScore

variable {k : Type} [Field k] {f g f' g' : k[X]}

-- Project 11 · P.M21141 · lines 49–55
-- Apply the common-order determinant obstruction directly at a single node.
private theorem localScore_pair_le (a : ℕ) (v : OnePoint k)
    (hne : f * g' - f' * g ≠ 0) :
    localScore a v v f g + localScore a v v f' g' ≤
      2 * (pointOrder v (pairDegree f g + pairDegree f' g') (f * g' - f' * g) : ℤ) := by
  let r := pointOrder v (pairDegree f g + pairDegree f' g') (f * g' - f' * g)
  by_contra! h
  have left : targetEquation v f g = 0 ∨ r + 1 ≤ pointOrder v (pairDegree f g) (targetEquation v f g) := by
    by_cases e : targetEquation v f g = 0
    · exact Or.inl e
    rw [localScore_of_ne_zero a v v e] at h
    have := localScore_le a v v f' g'
    right
    omega
  have right : targetEquation v f' g' = 0 ∨ r + 1 ≤ pointOrder v (pairDegree f' g') (targetEquation v f' g') := by
    by_cases e : targetEquation v f' g' = 0
    · exact Or.inl e
    rw [localScore_of_ne_zero a v v e] at h
    have := localScore_le a v v f g
    right
    omega
  suffices r + 1 ≤ r by omega
  dsimp only [r] at left right ⊢
  clear h r
  induction v using OnePoint.rec with
  | coe v =>
    simp only [pointOrder_coe, targetEquation_coe] at left right ⊢
    rw [le_rootMultiplicity_iff hne]
    have le : (X - C v) ^ (rootMultiplicity v (f * g' - f' * g) + 1) ∣ g - C v * f := by
      rcases left with e | e
      · rw [e]; exact dvd_zero _
      · exact (pow_dvd_pow _ e).trans (pow_rootMultiplicity_dvd _ _)
    have re : (X - C v) ^ (rootMultiplicity v (f * g' - f' * g) + 1) ∣ g' - C v * f' := by
      rcases right with e | e
      · rw [e]; exact dvd_zero _
      · exact (pow_dvd_pow _ e).trans (pow_rootMultiplicity_dvd _ _)
    have eq : f * g' - f' * g = f * (g' - C v * f') - f' * (g - C v * f) := by ring
    conv_rhs => rw [eq]
    exact dvd_sub (dvd_mul_of_dvd_right re _) (dvd_mul_of_dvd_right le _)
  | infty =>
    simp only [pointOrder_infty, targetEquation_infty] at left right ⊢
    have h₁ := natDegree_mul_le (p := f) (q := g')
    have h₂ := natDegree_mul_le (p := f') (q := g)
    have h₃ := natDegree_sub_le (f * g') (f' * g)
    have h₄ := right_le_pairDegree f g
    have h₅ := right_le_pairDegree f' g'
    rcases left with e | e <;> rcases right with e' | e'
    · exact False.elim (hne (by rw [e, e', zero_mul, zero_mul, sub_zero]))
    · have ee : (f * g' - f' * g).natDegree = (f' * g).natDegree := by rw [e, zero_mul, zero_sub, natDegree_neg]
      omega
    · have ee : (f * g' - f' * g).natDegree = (f * g').natDegree := by rw [e', zero_mul, sub_zero]
      omega
    · omega

-- Project 11 · P.M60514 · lines 39–49
/-- A nonzero determinant prevents a second positive score. -/
theorem score_add_nonpos (a : OnePoint k → ℕ) (N : Finset (OnePoint k))
    (hne : f * g' - f' * g ≠ 0) : score a N f g + score a N f' g' ≤ 0 := by
  have hdeg : (f * g' - f' * g).natDegree ≤ pairDegree f g + pairDegree f' g' := by
    refine (natDegree_sub_le _ _).trans (max_le ?_ ?_)
    · exact natDegree_mul_le.trans (Nat.add_le_add (left_le_pairDegree _ _) (right_le_pairDegree _ _))
    · rw [add_comm (pairDegree f g)]
      exact natDegree_mul_le.trans (Nat.add_le_add (left_le_pairDegree _ _) (right_le_pairDegree _ _))
  have sum := Finset.sum_le_sum (s := N) fun v _ => localScore_pair_le (a v) v hne
  rw [← Finset.mul_sum, ← Nat.cast_sum, Finset.sum_add_distrib] at sum
  have bound := sum_pointOrder_le hne hdeg N
  simp only [score, totalScore, id]
  omega

-- Project 11 · P.M21141 · lines 102–112
theorem ratio_mul {u : k} (hu : u ≠ 0) (s t : k) : ratio (u * s) (u * t) = ratio s t := by
  unfold ratio
  by_cases hs : s = 0
  · simp [hs]
  · rw [ite_eq_right hs, ite_eq_right (mul_ne_zero hu hs), mul_div_mul_left _ _ hu]

theorem projectiveMap_mul {u : k} (hu : u ≠ 0) (f g : k[X]) :
    projectiveMap (C u * f) (C u * g) = projectiveMap f g := by
  funext s
  induction s using OnePoint.rec with
  | infty => simp [projectiveMap, pairDegree, natDegree_C_mul hu, ratio_mul hu]
  | coe v => simp [projectiveMap, ratio_mul hu]

-- Project 11 · P.M01257 · lines 73–77 using P.M21141 · lines 56–59
theorem projectiveMap_of_cross_eq (h : IsCoprime f g) (h' : IsCoprime f' g')
    (e : f * g' = f' * g) : projectiveMap f g = projectiveMap f' g' := by
  obtain ⟨c, rfl, rfl⟩ : ∃ c, f' = c * f ∧ g' = c * g := by
    obtain ⟨u, v, huv⟩ := h
    exact ⟨u * f' + v * g', by linear_combination (-f') * huv - v * e,
      by linear_combination (-g') * huv + u * e⟩
  obtain ⟨u, hu, rfl⟩ := Polynomial.isUnit_iff.1 (h'.isUnit_of_dvd' (dvd_mul_right c f) (dvd_mul_right c g))
  exact (projectiveMap_mul hu.ne_zero f g).symm

-- Project 11 · P.M60514 · lines 39–49
theorem score_add_nonpos_of_map_ne (a : OnePoint k → ℕ) (N : Finset (OnePoint k))
    (h : IsCoprime f g) (h' : IsCoprime f' g') (hne : projectiveMap f g ≠ projectiveMap f' g') :
    score a N f g + score a N f' g' ≤ 0 :=
  score_add_nonpos a N (sub_ne_zero.mpr fun e => hne (projectiveMap_of_cross_eq h h' e))

-- Project 11 · P.M21141 · lines 114–120
theorem localScore_lipschitz (a a' : ℕ) (b l : OnePoint k) (f g : k[X]) :
    |localScore a b l f g - localScore a' b l f g| ≤ |(a : ℤ) - a'| := by
  unfold localScore
  split_ifs
  · exact le_rfl
  · rw [abs_le]
    rcases abs_cases ((a : ℤ) - a') with h | h <;> omega

-- Project 11 · P.M01257 · lines 78–81
theorem score_lipschitz (a a' : OnePoint k → ℕ) (N : Finset (OnePoint k)) (f g : k[X]) :
    |score a N f g - score a' N f g| ≤ ∑ v ∈ N, |(a v : ℤ) - a' v| := by
  rw [score, score, totalScore, totalScore, sub_sub_sub_cancel_right, ← Finset.sum_sub_distrib]
  exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun v _ => localScore_lipschitz _ _ _ _ f g)

end RationalAbcReading.Preliminary.Exchange.ProjectiveScore
