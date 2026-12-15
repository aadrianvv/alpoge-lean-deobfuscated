import RationalAbc.ScoreBasis
import Mathlib.Algebra.Polynomial.Expand
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Data.Int.ConditionallyCompleteOrder

/-!
# Frobenius preserves optimality

Even weights give a score gap. A positive score is automatically
maximal. A maximizer also forces every competing quotient either to
agree as a projective map or to score at most the negative maximum.

Now work over the prime field. Replacing X by X^p and multiplying
every weight by p scales the score by p. The zero-maximum case of
optimality needs care. Expanding both interpolating pairs preserves
their equal degrees and the determinant identity, which rules out
a positive score after expansion.

Reading edition of Alpöge–Anonymous–Claude, project 11, P.M60514.
-/

open Polynomial
noncomputable section

namespace RationalAbcReading.Preliminary.Exchange.ProjectiveScore

section Maxima
variable {k : Type} [Field k] {a : OnePoint k → ℕ} {N : Finset (OnePoint k)} {f g f' g' : k[X]}

-- Project 11 · P.M60514 · lines 15–37
theorem twice_half {ι : Type} {a : ι → ℕ} (ha : ∀ v, Even (a v)) : (fun v => 2 * (a v / 2)) = a :=
  funext fun v => Nat.two_mul_div_two_of_even (ha v)

theorem score_gap (ha : ∀ v, Even (a v)) (N : Finset (OnePoint k)) :
    ∃ G : ℕ, ∀ f g : k[X], IsCoprime f g → score a N f g = 2 * G ∨ score a N f g ≤ -(2 * G) := by
  obtain ⟨G, x, y, x', y', hG, h, h', hd⟩ := exists_gap_basis (fun v => a v / 2) N id id (Set.injOn_id _)
  refine ⟨G, fun f g hfg => ?_⟩
  have key := score_dichotomy (Set.injOn_id _) hG h h' hd hfg
  rw [twice_half ha] at key
  by_cases e : f * y = g * x
  · exact Or.inl (key.1 e)
  · exact Or.inr (key.2 e)

theorem maximizing_score_nonneg (ha : ∀ v, Even (a v)) (h : Maximizes a N f g) : 0 ≤ score a N f g := by
  obtain ⟨f₀, g₀, h₀, h0⟩ := exists_nonnegative_maximizer a ha N
  exact h0.trans (h.2 f₀ g₀ h₀.1)

theorem maximizes_of_positive (ha : ∀ v, Even (a v)) (h : IsCoprime f g) (hp : 0 < score a N f g) : Maximizes a N f g := by
  obtain ⟨G, hG⟩ := score_gap ha N
  refine ⟨h, fun f' g' h' => ?_⟩
  have h1 := hG f g h
  have h2 := hG f' g' h'
  omega

-- Project 11 · P.M60514 · lines 39–54
theorem map_eq_or_score_le_neg (ha : ∀ v, Even (a v)) (h : Maximizes a N f g) (h' : IsCoprime f' g') :
    projectiveMap f g = projectiveMap f' g' ∨ score a N f' g' ≤ -score a N f g := by
  obtain ⟨G, hG⟩ := score_gap ha N
  have h0 := maximizing_score_nonneg ha h
  have h1 := hG f g h.1
  have h2 := hG f' g' h'
  have h3 := h.2 f' g' h'
  by_cases hp : 0 < score a N f' g'
  · exact Or.inl (projectiveMap_of_cross_eq h.1 h' (cross_eq_of_positive ha h.1 h' (by omega) hp))
  · right
    omega

theorem map_eq_of_positive (ha : ∀ v, Even (a v)) (h : Maximizes a N f g) (h' : IsCoprime f' g')
    (hp : 0 < score a N f' g') : projectiveMap f g = projectiveMap f' g' := by
  have h0 := maximizing_score_nonneg ha h
  exact (map_eq_or_score_le_neg ha h h').resolve_right (by omega)

-- Project 11 · P.M60514 · lines 56–73
/-- For even weights, `exists_nonnegative_maximizer` gives a pair attaining this supremum. -/
def maxScore (a : OnePoint k → ℕ) (N : Finset (OnePoint k)) : ℤ :=
  sSup {x | ∃ f g : k[X], IsCoprime f g ∧ score a N f g = x}

theorem maxScore_eq (h : Maximizes a N f g) : maxScore a N = score a N f g := by
  refine IsGreatest.csSup_eq ⟨⟨f, g, h.1, rfl⟩, ?_⟩
  rintro _ ⟨f', g', h', rfl⟩
  exact h.2 f' g' h'

theorem maxScore_lipschitz {a' : OnePoint k → ℕ} (ha : ∀ v, Even (a v)) (ha' : ∀ v, Even (a' v)) :
    |maxScore a N - maxScore a' N| ≤ ∑ v ∈ N, |(a v : ℤ) - a' v| := by
  obtain ⟨f, g, h, -⟩ := exists_nonnegative_maximizer a ha N
  obtain ⟨f', g', h', -⟩ := exists_nonnegative_maximizer a' ha' N
  have h1 := abs_le.1 (score_lipschitz a a' N f g)
  have h2 := abs_le.1 (score_lipschitz a a' N f' g')
  have h3 := h.2 f' g' h'.1
  have h4 := h'.2 f g h.1
  rw [maxScore_eq h, maxScore_eq h', abs_le]
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

-- Project 11 · P.M60514 · lines 75–84
theorem score_le_weight (a : OnePoint k → ℕ) (N : Finset (OnePoint k)) (f g : k[X]) :
    score a N f g ≤ ∑ v ∈ N, (a v : ℤ) := by
  have h : ∑ v ∈ N, localScore (a v) (id v) (id v) f g ≤ ∑ v ∈ N, (a v : ℤ) := by
    refine Finset.sum_le_sum fun v _ => ?_
    unfold localScore
    split_ifs
    · exact le_rfl
    · exact min_le_left _ _
  unfold score totalScore
  omega
end Maxima

section Expand
variable {k : Type} [Field k]

-- Project 11 · P.M60514 · lines 90–104
theorem pairDegree_expand (q : ℕ) (f g : k[X]) : pairDegree (expand k q f) (expand k q g) = q * pairDegree f g := by
  simp only [pairDegree, natDegree_expand, mul_comm _ q, mul_max]

theorem targetEquation_expand (q : ℕ) (l : OnePoint k) (f g : k[X]) :
    targetEquation l (expand k q f) (expand k q g) = expand k q (targetEquation l f g) := by
  induction l using OnePoint.rec with
  | infty => rfl
  | coe v => simp [targetEquation]

theorem rootMultiplicity_pow_of_ne_zero (v : k) (q : k[X]) {n : ℕ} (hn : n ≠ 0) :
    rootMultiplicity v (q ^ n) = n * rootMultiplicity v q := by
  classical
  by_cases hq : q = 0
  · simp [hq, hn]
  rw [← count_roots, roots_pow, Multiset.count_nsmul, count_roots]

variable {p : ℕ} [Fact p.Prime]

-- Project 11 · P.M60514 · lines 108–141
theorem pointOrder_expand (b : OnePoint (ZMod p)) (D : ℕ) (q : (ZMod p)[X]) :
    pointOrder b (p * D) (expand _ p q) = p * pointOrder b D q := by
  induction b using OnePoint.rec with
  | infty => simp [pointOrder, natDegree_expand, Nat.mul_sub, mul_comm p q.natDegree]
  | coe v =>
    change rootMultiplicity v _ = p * rootMultiplicity v q
    rw [ZMod.expand_card, rootMultiplicity_pow_of_ne_zero v q (Fact.out : p.Prime).ne_zero]

theorem localScore_expand (a : ℕ) (b l : OnePoint (ZMod p)) (f g : (ZMod p)[X]) :
    localScore (p * a) b l (expand _ p f) (expand _ p g) = p * localScore a b l f g := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  unfold localScore
  rw [targetEquation_expand, pairDegree_expand, pointOrder_expand]
  simp only [expand_eq_zero hp]
  split_ifs
  · push_cast
    rfl
  · rw [mul_min_of_nonneg _ _ (Int.natCast_nonneg p)]
    push_cast
    congr 1
    ring

theorem score_expand_prime (a : OnePoint (ZMod p) → ℕ) (N : Finset (OnePoint (ZMod p))) (f g : (ZMod p)[X]) :
    score (fun v => p * a v) N (expand _ p f) (expand _ p g) = p * score a N f g := by
  simp only [score, totalScore, localScore_expand, pairDegree_expand, mul_sub, Finset.mul_sum]
  push_cast
  ring

theorem projectiveMap_expand_prime (f g : (ZMod p)[X]) : projectiveMap (expand _ p f) (expand _ p g) = projectiveMap f g := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  funext s
  induction s using OnePoint.rec with
  | infty => simp [projectiveMap, pairDegree_expand, coeff_expand_mul' hp]
  | coe v => simp [projectiveMap, expand_eval, ZMod.pow_card]

-- Project 11 · P.M60514 · lines 143–169
theorem meetsOrders_expand {ι : Type} {n : ι → ℕ} {N : Finset ι} {b l : ι → OnePoint (ZMod p)} {D : ℕ}
    {x y : (ZMod p)[X]} (h : MeetsOrders n N b l D x y) :
    MeetsOrders (fun v => p * n v) N b l (p * D) (expand _ p x) (expand _ p y) := by
  obtain ⟨hx, hy, h⟩ := h
  refine ⟨?_, ?_, fun v hv => ?_⟩
  · rw [natDegree_expand, mul_comm]
    exact Nat.mul_le_mul_left p hx
  · rw [natDegree_expand, mul_comm]
    exact Nat.mul_le_mul_left p hy
  · rw [targetEquation_expand, pointOrder_expand]
    rcases h v hv with h | h
    · left
      rw [h, map_zero]
    · right
      rw [mul_left_comm]
      exact Nat.mul_le_mul_left p h

theorem finiteModulus_expand {ι : Type} (n : ι → ℕ) (N : Finset ι) (b : ι → OnePoint (ZMod p)) :
    finiteModulus (fun v => p * n v) N b = expand _ p (finiteModulus n N b) := by
  rw [ZMod.expand_card, finiteModulus, finiteModulus, ← Finset.prod_pow]
  refine Finset.prod_congr rfl fun v _ => ?_
  induction b v using OnePoint.rec with
  | infty => simp
  | coe c =>
    simp only [OnePoint.elim_some, ← pow_mul]
    congr 1
    ring

-- Project 11 · P.M60514 · lines 171–204
/-- Positive scores remain positive. At score zero, expand the entire
interpolation basis to rule out a new positive scorer. -/
theorem maximizes_expand_prime {a : OnePoint (ZMod p) → ℕ} (ha : ∀ v, Even (a v)) {N : Finset (OnePoint (ZMod p))}
    {f g : (ZMod p)[X]} (h : Maximizes a N f g) : Maximizes (fun v => p * a v) N (expand _ p f) (expand _ p g) := by
  have hp : (0 : ℤ) < p := Int.natCast_pos.2 (Fact.out : p.Prime).pos
  have hfg : IsCoprime (expand _ p f) (expand _ p g) := h.1.map (expand (ZMod p) p).toRingHom
  rcases (maximizing_score_nonneg ha h).lt_or_eq with h0 | h0
  · refine maximizes_of_positive (fun v => (ha v).mul_left p) hfg ?_
    rw [score_expand_prime]
    exact mul_pos hp h0
  refine ⟨hfg, fun f' g' h' => ?_⟩
  rw [score_expand_prime, ← h0, mul_zero]
  obtain ⟨G, x, y, x', y', hG, hs, hs', hd⟩ := exists_gap_basis (fun v => a v / 2) N id id (Set.injOn_id _)
  have gap_zero : G = 0 := by
    have key := score_dichotomy (Set.injOn_id _) hG hs hs' hd h.1
    rw [twice_half ha] at key
    unfold score at h0
    by_cases e : f * y = g * x
    · have := key.1 e
      omega
    · have := key.2 e
      omega
  subst gap_zero
  have expandedLeft := meetsOrders_expand hs
  have expandedRight := meetsOrders_expand hs'
  simp only [Nat.sub_zero, Nat.add_zero, Finset.mul_sum] at expandedLeft expandedRight
  have hd' : expand _ p x * expand _ p y' - expand _ p y * expand _ p x' =
      finiteModulus (fun v => p * (a v / 2)) N id := by
    rw [finiteModulus_expand, ← hd, map_sub, map_mul, map_mul]
  have key := score_dichotomy (G := 0) (Set.injOn_id _) (Nat.zero_le _) expandedLeft expandedRight hd' h'
  have weight_eq : (fun v => 2 * (p * (a v / 2))) = fun v => p * a v := funext fun v => by
    rw [mul_left_comm, Nat.two_mul_div_two_of_even (ha v)]
  rw [weight_eq] at key
  by_cases e : f' * expand _ p y = g' * expand _ p x
  · exact (key.1 e).le.trans (by simp)
  · exact (key.2 e).trans (by simp)
end Expand

end RationalAbcReading.Preliminary.Exchange.ProjectiveScore
