import RationalAbc.OrderCost

/-!
# A maximizing quotient from two interpolation degrees

For even weights 2n, write S for the sum of the n's. The basis
degrees have the form S − G and S + G. The first pair gives
a quotient of score 2G. Every other quotient has score at most
−2G because it is independent of the first pair.

This gives a nonnegative maximum and explains why any two
positive scorers agree as rational functions.

Reading edition of Alpöge–Anonymous–Claude, project 11, P.M01257.
The last two lemmas appear in ScoreSeparation.
-/

open Polynomial
noncomputable section

namespace RationalAbcReading.Preliminary.Exchange.ProjectiveScore

variable {k : Type} [Field k] {ι : Type}

-- Project 11 · P.M01257 · lines 15–23
theorem exists_gap_basis (n : ι → ℕ) (N : Finset ι) (b l : ι → OnePoint k) (hb : Set.InjOn b N) :
    ∃ (G : ℕ) (x y x' y' : k[X]), G ≤ ∑ v ∈ N, n v ∧ MeetsOrders n N b l (∑ v ∈ N, n v - G) x y ∧
      MeetsOrders n N b l (∑ v ∈ N, n v + G) x' y' ∧ x * y' - y * x' = finiteModulus n N b := by
  obtain ⟨D, D', x, y, x', y', hD, hsum, h, h', hd⟩ := exists_basis (fun v => 2 * n v) N b l hb
  rw [← Finset.mul_sum] at hsum
  refine ⟨∑ v ∈ N, n v - D, x, y, x', y', Nat.sub_le _ _, meetsOrders_iff.2 ?_, meetsOrders_iff.2 ?_,
    hd.trans (nodeProduct_even n N b)⟩
  · rwa [show ∑ v ∈ N, n v - (∑ v ∈ N, n v - D) = D by omega]
  · rwa [show ∑ v ∈ N, n v + (∑ v ∈ N, n v - D) = D' by omega]

-- Project 11 · P.M01257 · lines 24–39
/-- The first quotient scores 2G, possibly zero. Every other
quotient scores at most −2G. -/
theorem score_dichotomy {n : ι → ℕ} {N : Finset ι} {b l : ι → OnePoint k} (hb : Set.InjOn b N) {G : ℕ}
    {x y x' y' : k[X]} (hG : G ≤ ∑ v ∈ N, n v) (h : MeetsOrders n N b l (∑ v ∈ N, n v - G) x y)
    (h' : MeetsOrders n N b l (∑ v ∈ N, n v + G) x' y') (hd : x * y' - y * x' = finiteModulus n N b) {f g : k[X]}
    (hfg : IsCoprime f g) : (f * y = g * x → totalScore (fun v => 2 * n v) N b l f g = 2 * G) ∧
      (f * y ≠ g * x → totalScore (fun v => 2 * n v) N b l f g ≤ -(2 * G)) := by
  rw [meetsOrders_iff] at h h'
  have hsum : ∑ v ∈ N, 2 * n v = 2 * ∑ v ∈ N, n v := (Finset.mul_sum _ _ _).symm
  have det_ne : x * y' - y * x' ≠ 0 := by
    rw [hd, ← nodeProduct_even]
    exact nodeProduct_ne_zero _ N b
  rw [totalScore_eq]
  refine ⟨fun e => ?_, fun e => ?_⟩
  · have := cost_eq_basis_degree hb h h' (by omega) det_ne hfg e
    omega
  · have := cost_lower_of_independent hb h e
    omega

-- Project 11 · P.M01257 · lines 40–49
private theorem exists_winning_line {a : OnePoint k → ℕ} (ha : ∀ v, Even (a v)) (N : Finset (OnePoint k)) :
    ∃ (G : ℕ) (x y : k[X]), (x ≠ 0 ∨ y ≠ 0) ∧ ∀ f g, IsCoprime f g →
      (f * y = g * x → score a N f g = 2 * G) ∧ (f * y ≠ g * x → score a N f g ≤ -(2 * G)) := by
  obtain ⟨n, rfl⟩ : ∃ n : OnePoint k → ℕ, a = fun v => 2 * n v :=
    ⟨fun v => a v / 2, funext fun v => (Nat.two_mul_div_two_of_even (ha v)).symm⟩
  obtain ⟨G, x, y, x', y', hG, h, h', hd⟩ := exists_gap_basis n N id id (Set.injOn_id _)
  refine ⟨G, x, y, ?_, fun f g hfg => score_dichotomy (Set.injOn_id _) hG h h' hd hfg⟩
  by_contra! h0
  rw [h0.1, h0.2, zero_mul, zero_mul, sub_zero, ← nodeProduct_even] at hd
  exact nodeProduct_ne_zero _ _ _ hd.symm

-- Project 11 · P.M01257 · lines 50–59
theorem exists_nonnegative_maximizer (a : OnePoint k → ℕ) (ha : ∀ v, Even (a v)) (N : Finset (OnePoint k)) :
    ∃ f g, Maximizes a N f g ∧ 0 ≤ score a N f g := by
  obtain ⟨G, x, y, -, scores⟩ := exists_winning_line ha N
  obtain ⟨f, g, hfg, e⟩ := primitive_pair x y
  have hG := (scores f g hfg).1 e
  refine ⟨f, g, ⟨hfg, fun f' g' h' => ?_⟩, by omega⟩
  by_cases e' : f' * y = g' * x
  · rw [hG, (scores f' g' h').1 e']
  · have := (scores f' g' h').2 e'
    omega

-- Project 11 · P.M01257 · lines 60–72
theorem cross_eq_of_positive {a : OnePoint k → ℕ} (ha : ∀ v, Even (a v)) {N : Finset (OnePoint k)} {f g f' g' : k[X]}
    (h : IsCoprime f g) (h' : IsCoprime f' g') (hp : 0 < score a N f g) (hp' : 0 < score a N f' g') :
    f * g' = f' * g := by
  obtain ⟨G, x, y, hxy, scores⟩ := exists_winning_line ha N
  have par : ∀ {f g : k[X]}, IsCoprime f g → 0 < score a N f g → f * y = g * x := fun {f g} h hp => by
    by_contra e
    have := (scores f g h).2 e
    omega
  have e := par h hp
  have e' := par h' hp'
  rcases hxy with hx | hy
  · exact mul_right_cancel₀ hx (by linear_combination f' * e - f * e')
  · exact mul_right_cancel₀ hy (by linear_combination g' * e - g * e')

end RationalAbcReading.Preliminary.Exchange.ProjectiveScore
