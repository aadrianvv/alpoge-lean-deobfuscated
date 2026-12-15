import RationalAbc.ScoreWronskian
import RationalAbc.FrobeniusScore

/-!
# Large scores on three nodes come from Frobenius

Over the prime field, remove common Frobenius powers until the
Wronskian is nonzero. If the remaining degree is D, the three-node
score is at most 3a/(2D+1), at integer weight a. Thus beating 3a/5
requires degree one after removing the powers.

A positive scorer cannot miss any of the three nodes. The degree-one
quotient must therefore fix all three, hence is X. Restoring the
powers gives X^(p^i).

Reading edition of Alpöge–Anonymous–Claude, project 11, P.M90542.
The initial identities and final evaluations appear in FrobeniusScore.
-/

open Polynomial
noncomputable section

namespace RationalAbcReading.Preliminary.Exchange.ProjectiveScore

variable {p : ℕ} [Fact p.Prime]

-- Project 11 · P.M90542 · lines 23–42
/-- For a coprime pair with zero Wronskian, both derivatives vanish.
Removing a p-th power strictly decreases positive degree. -/
theorem exists_pth_root {f : (ZMod p)[X]} (hf : derivative f = 0) : ∃ f₀, f = f₀ ^ p :=
  ⟨contract p f, by rw [← ZMod.expand_card, expand_contract p hf (Fact.out : p.Prime).ne_zero]⟩

theorem extract_frobenius {f g : (ZMod p)[X]} (h : IsCoprime f g) (hD : pairDegree f g ≠ 0) :
    ∃ (i : ℕ) (f₀ g₀ : (ZMod p)[X]), f = f₀ ^ p ^ i ∧ g = g₀ ^ p ^ i ∧ IsCoprime f₀ g₀ ∧ wronskian f₀ g₀ ≠ 0 := by
  induction hn : pairDegree f g using Nat.strong_induction_on generalizing f g with
  | _ n ih =>
    by_cases hW : wronskian f g = 0
    swap
    · exact ⟨0, f, g, by simp, by simp, h, hW⟩
    obtain ⟨hf, hg⟩ := h.wronskian_eq_zero_iff.1 hW
    obtain ⟨f₁, rfl⟩ := exists_pth_root hf
    obtain ⟨g₁, rfl⟩ := exists_pth_root hg
    have hp : 1 < p := (Fact.out : p.Prime).one_lt
    rw [pairDegree_pow] at hD hn
    have degree_ne : pairDegree f₁ g₁ ≠ 0 := right_ne_zero_of_mul hD
    have h₁ : IsCoprime f₁ g₁ := (IsCoprime.pow_iff (by omega) (by omega)).1 h
    have hlt : pairDegree f₁ g₁ < n := hn ▸ lt_mul_of_one_lt_left (Nat.pos_of_ne_zero degree_ne) hp
    obtain ⟨i, f₀, g₀, rfl, rfl, h₀, wronskian_ne⟩ := ih _ hlt h₁ degree_ne rfl
    exact ⟨i + 1, f₀, g₀, by rw [← pow_mul, pow_succ], by rw [← pow_mul, pow_succ], h₀, wronskian_ne⟩

-- Project 11 · P.M90542 · lines 44–47
theorem targetOrder_pow_prime {f g : (ZMod p)[X]} (h : IsCoprime f g) (hD : pairDegree f g ≠ 0) (i : ℕ)
    (v : OnePoint (ZMod p)) : pointOrder v (pairDegree (f ^ p ^ i) (g ^ p ^ i)) (targetEquation v (f ^ p ^ i) (g ^ p ^ i)) =
      p ^ i * pointOrder v (pairDegree f g) (targetEquation v f g) := by
  rw [pairDegree_pow, targetEquation_pow_prime_pow, pointOrder_pow fun e => hD (degree_zero_of_target_eq_zero h e)]

-- Project 11 · P.M90542 · lines 49–80
/-- For each local minimum use its first bound D+1 times and its second
bound D times, then sum and use the Wronskian estimate. -/
theorem score_wronskian_bound (a : ℕ) {N : Finset (OnePoint (ZMod p))} (h3 : N.card = 3) {f g : (ZMod p)[X]}
    (h : IsCoprime f g) (hW : wronskian f g ≠ 0) (i : ℕ) :
    (2 * pairDegree f g + 1) * score (fun _ => a) N (f ^ p ^ i) (g ^ p ^ i) ≤ 3 * a := by
  have degree_bound := wronskian_degree hW
  have hD : pairDegree f g ≠ 0 := by omega
  have hq : p ^ i ≠ 0 := pow_ne_zero _ (Fact.out : p.Prime).ne_zero
  have hsum := sum_agreement_le hW N
  rw [score_of_positive_degree a N h.pow (by rw [pairDegree_pow]; exact mul_ne_zero hq hD)]
  simp only [targetOrder_pow_prime h hD]
  rw [pairDegree_pow]
  set D := pairDegree f g
  set q := p ^ i
  set o : OnePoint (ZMod p) → ℕ := fun v => pointOrder v D (targetEquation v f g)
  have local_bound : ∀ v ∈ N, (2 * D + 1 : ℤ) * min (a : ℤ) (2 * (q * o v : ℕ) - a) ≤ a + 2 * D * q * o v := by
    intro v _
    have h₁ := min_le_left (a : ℤ) (2 * (q * o v : ℕ) - a)
    have h₂ := min_le_right (a : ℤ) (2 * (q * o v : ℕ) - a)
    have h₃ := mul_le_mul_of_nonneg_left h₁ (show (0 : ℤ) ≤ D + 1 by positivity)
    have h₄ := mul_le_mul_of_nonneg_left h₂ (show (0 : ℤ) ≤ D by positivity)
    push_cast at h₃ h₄ ⊢
    linarith
  have hs := Finset.sum_le_sum local_bound
  rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, h3, ← Finset.mul_sum] at hs
  have hsum' : (∑ v ∈ N, (o v : ℤ)) ≤ 2 * D + 1 := by
    have : ∑ v ∈ N, o v ≤ 2 * D + 1 := by
      change ∑ v ∈ N, o v + 2 ≤ 2 * D + N.card at hsum
      omega
    exact_mod_cast this
  have h₅ := mul_le_mul_of_nonneg_left hsum' (show (0 : ℤ) ≤ 2 * D * q by positivity)
  simp only [nsmul_eq_mul] at hs
  push_cast at hs ⊢
  linarith

-- Project 11 · P.M90542 · lines 82–95
theorem score_nonpos_of_missed_node {k : Type} [Field k] (a : ℕ) {N : Finset (OnePoint k)} (h3 : N.card = 3)
    {f g : k[X]} (h : IsCoprime f g) (hD : pairDegree f g ≠ 0) {v : OnePoint k} (hv : v ∈ N)
    (ho : pointOrder v (pairDegree f g) (targetEquation v f g) = 0) : score (fun _ => a) N f g ≤ 0 := by
  classical
  rw [score_of_positive_degree a N h hD, ← Finset.add_sum_erase N _ hv, ho]
  have local_bound : ∀ w ∈ N.erase v, min (a : ℤ) (2 * pointOrder w (pairDegree f g) (targetEquation w f g) - a) ≤ pairDegree f g := by
    intro w _
    have := targetOrder_le h hD w
    omega
  have hs := Finset.sum_le_sum local_bound
  rw [Finset.sum_const, Finset.card_erase_of_mem hv, h3] at hs
  simp only [nsmul_eq_mul] at hs
  push_cast at hs ⊢
  omega

-- Project 11 · P.M90542 · lines 97–108
theorem degree_monomial_quotient {k : Type} [Field k] {f : k[X]} {n : ℕ} (h : IsCoprime f (f * X ^ n)) :
    pairDegree f (f * X ^ n) = n := by
  have hu : IsUnit f := h.isUnit_of_dvd (dvd_mul_right _ _)
  rw [pairDegree, natDegree_mul_X_pow _ hu.ne_zero, natDegree_eq_zero_of_isUnit hu]
  simp

theorem score_monomial_le {k : Type} [Field k] (a : ℕ) {N : Finset (OnePoint k)} (h3 : N.card = 3) {f : k[X]}
    {n : ℕ} (hn : n ≠ 0) (h : IsCoprime f (f * X ^ n)) :
    score (fun _ => a) N f (f * X ^ n) ≤ min (3 * a - 2 * n : ℤ) (4 * n - 3 * a) := by
  have := score_le_of_positive_degree a N h (by rwa [degree_monomial_quotient h])
  rw [degree_monomial_quotient h, h3] at this
  omega

-- Project 11 · P.M90542 · lines 110–134
/-- The exceptional quotient has degree p^e and can earn a positive
score only in the strict window 2p^e < 3a < 4p^e. -/
theorem score_le_or_frobenius (a : ℕ) {N : Finset (OnePoint (ZMod p))} (h3 : N.card = 3) {f g : (ZMod p)[X]}
    (h : IsCoprime f g) :
    5 * score (fun _ => a) N f g ≤ 3 * a ∨ ∃ e, g = f * X ^ p ^ e ∧ 2 * p ^ e < 3 * a ∧ 3 * a < 4 * p ^ e := by
  by_cases hD : pairDegree f g = 0
  · have := score_constPair_le a N h hD
    rw [h3] at this
    left
    omega
  by_cases hneg : score (fun _ => a) N f g ≤ 0
  · left
    omega
  obtain ⟨i, f₀, g₀, rfl, rfl, h₀, hW⟩ := extract_frobenius h hD
  have hq : p ^ i ≠ 0 := pow_ne_zero _ (Fact.out : p.Prime).ne_zero
  have core_degree_ne : pairDegree f₀ g₀ ≠ 0 := fun e => hD (by rw [pairDegree_pow, e, mul_zero])
  by_cases h₁ : pairDegree f₀ g₀ = 1
  · have hfix : ∀ v ∈ N, pointOrder v 1 (targetEquation v f₀ g₀) ≠ 0 := fun v hv e =>
      hneg (score_nonpos_of_missed_node a h3 h hD hv (by rw [targetOrder_pow_prime h₀ core_degree_ne, h₁, e, mul_zero]))
    obtain rfl := degree_one_fixing_three h₁ h3 hfix
    rw [mul_pow] at h hneg ⊢
    have := score_monomial_le a h3 hq h
    exact Or.inr ⟨i, rfl, by omega, by omega⟩
  · have hb := score_wronskian_bound a h3 h₀ hW i
    have h₂ : (2 : ℤ) ≤ pairDegree f₀ g₀ := by omega
    left
    nlinarith

end RationalAbcReading.Preliminary.Exchange.ProjectiveScore
