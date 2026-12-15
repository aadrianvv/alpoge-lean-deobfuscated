import RationalAbc.OrderBasis
import RationalAbc.ScoreSeparation
import Mathlib.RingTheory.EuclideanDomain
/-!
# The least interpolation degree of a polynomial quotient

Assume distinct nodes and write a quotient as g/f with f and g
coprime. Multiply both by a nonzero polynomial c to interpolate.
Each node where the target equation lacks r orders of vanishing
requires r orders from c. Summing the shortfalls and adding the
degree of the primitive pair gives the least possible ambient degree.

For two independent interpolating pairs whose degrees sum to
the total prescribed order, this least degree is attained.

Reading edition of Alpöge–Anonymous–Claude, project 11, P.M21141.
The last three lemmas appear in ScoreSeparation.
-/

open Polynomial
noncomputable section

namespace RationalAbcReading.Preliminary.Exchange.ProjectiveScore

variable {k : Type} [Field k] {ι : Type}

-- Project 11 · P.M21141 · lines 13–33
open Classical in
def orderShortfall (a : ℕ) (b l : OnePoint k) (f g : k[X]) : ℕ :=
  if targetEquation l f g = 0 then 0 else a - pointOrder b (pairDegree f g) (targetEquation l f g)

def orderCost (a : ι → ℕ) (N : Finset ι) (b l : ι → OnePoint k) (f g : k[X]) : ℕ :=
  ∑ v ∈ N, orderShortfall (a v) (b v) (l v) f g + pairDegree f g

theorem localScore_eq (a : ℕ) (b l : OnePoint k) (f g : k[X]) : localScore a b l f g = a - 2 * orderShortfall a b l f g := by
  unfold localScore orderShortfall
  split_ifs
  · simp
  · omega

theorem totalScore_eq (a : ι → ℕ) (N : Finset ι) (b l : ι → OnePoint k) (f g : k[X]) :
    totalScore a N b l f g = (∑ v ∈ N, a v : ℕ) - 2 * orderCost a N b l f g := by
  simp only [totalScore, orderCost, localScore_eq, Finset.sum_sub_distrib, ← Finset.mul_sum]
  push_cast
  ring

theorem equation_le_pairDegree (l : OnePoint k) (f g : k[X]) : (targetEquation l f g).natDegree ≤ pairDegree f g :=
  targetEquation_degree_le l (le_max_left _ _) (le_max_right _ _)

variable {a : ι → ℕ} {N : Finset ι} {b l : ι → OnePoint k} {D D' : ℕ} {x y x' y' f g : k[X]}

-- Project 11 · P.M21141 · lines 37–47
/-- Multiply by the product of the missing node factors. -/
theorem interpolate_at_cost (a : ι → ℕ) (N : Finset ι) (b l : ι → OnePoint k) (f g : k[X]) :
    ∃ c : k[X], c ≠ 0 ∧ Interpolates a N b l (orderCost a N b l f g) (c * f) (c * g) := by
  classical
  have h : Interpolates (fun v => a v - orderShortfall (a v) (b v) (l v) f g) N b l (pairDegree f g) f g := by
    refine ⟨le_max_left _ _, le_max_right _ _, fun v _ => (vanishesTo_iff (equation_le_pairDegree _ f g)).2 ?_⟩
    unfold orderShortfall
    split_ifs with h0
    · exact Or.inl h0
    · exact Or.inr (by omega)
  exact ⟨_, nodeProduct_ne_zero _ N b, h.mul (nodeProduct_degree _ N b) (fun v hv => vanishesTo_nodeProduct _ b hv)
    fun v _ => by omega⟩

-- Project 11 · P.M21141 · lines 49–69
theorem cost_lower_of_independent (hb : Set.InjOn b N) (h : Interpolates a N b l D x y) (distinct : f * y ≠ g * x) :
    ∑ v ∈ N, a v ≤ orderCost a N b l f g + D := by
  obtain ⟨c, hc, hs⟩ := interpolate_at_cost a N b l f g
  refine hs.degree_sum_ge hb h fun e => mul_ne_zero hc (sub_ne_zero.2 distinct) ?_
  rw [← e]
  ring

theorem common_multiplier (hfg : IsCoprime f g) (e : f * y = g * x) : ∃ c, x = c * f ∧ y = c * g := by
  obtain ⟨p, q, hpq⟩ := hfg
  exact ⟨p * x + q * y, by linear_combination (-x) * hpq - q * e, by linear_combination (-y) * hpq + p * e⟩

theorem pairDegree_mul {c : k[X]} (hc : c ≠ 0) (hfg : IsCoprime f g) :
    pairDegree (c * f) (c * g) = c.natDegree + pairDegree f g := by
  unfold pairDegree
  by_cases hf : f = 0
  · have hg : g ≠ 0 := hfg.ne_zero_or_ne_zero.resolve_left (not_not.2 hf)
    simp [hf, natDegree_mul hc hg]
  by_cases hg : g = 0
  · simp [hg, natDegree_mul hc hf]
  rw [natDegree_mul hc hf, natDegree_mul hc hg]
  omega

-- Project 11 · P.M21141 · lines 71–85
/-- Every common multiplier must supply all missing orders. -/
theorem cost_le_of_interpolation (hb : Set.InjOn b N) (hfg : IsCoprime f g) {c : k[X]} (hc : c ≠ 0)
    (h : Interpolates a N b l D (c * f) (c * g)) : orderCost a N b l f g ≤ D := by
  have hD : c.natDegree + pairDegree f g ≤ D := pairDegree_mul hc hfg ▸ max_le h.left_degree h.right_degree
  obtain ⟨E, rfl⟩ : ∃ E, D = E + pairDegree f g := ⟨D - pairDegree f g, by omega⟩
  have hE : c.natDegree ≤ E := by omega
  have missing : ∀ v ∈ N, VanishesTo (b v) E (orderShortfall (a v) (b v) (l v) f g) c := fun v hv => by
    unfold orderShortfall
    split_ifs with h0
    · exact vanishesTo_order_zero _ _ _
    · have h1 := (vanishesTo_iff_of_ne_zero (targetEquation_mul (l v) c f g ▸ mul_ne_zero hc h0) (h.target_degree v)).1 (h.vanishes v hv)
      rw [targetEquation_mul, pointOrder_mul _ hE (equation_le_pairDegree _ f g) hc h0] at h1
      exact (vanishesTo_iff_of_ne_zero hc hE).2 (by omega)
  obtain ⟨e, -, he, -⟩ := factor_nodes _ b N hb hc hE missing
  unfold orderCost
  omega

-- Project 11 · P.M21141 · lines 87–100
/-- The first basis vector supplies the upper bound. The determinant
against the second supplies the matching lower bound. -/
theorem cost_eq_basis_degree (hb : Set.InjOn b N) (h : Interpolates a N b l D x y) (h' : Interpolates a N b l D' x' y')
    (hD : D + D' = ∑ v ∈ N, a v) (hd : x * y' - y * x' ≠ 0) (hfg : IsCoprime f g) (e : f * y = g * x) :
    orderCost a N b l f g = D := by
  obtain ⟨c, rfl, rfl⟩ := common_multiplier hfg e
  have hc : c ≠ 0 := fun e => hd (by simp [e])
  have distinct : f * y' ≠ g * x' := fun e => hd (by linear_combination c * e)
  have h1 := cost_lower_of_independent hb h' distinct
  have h2 := cost_le_of_interpolation hb hfg hc h
  omega

theorem primitive_pair (x y : k[X]) : ∃ f g : k[X], IsCoprime f g ∧ f * y = g * x := by
  classical
  let _ := EuclideanDomain.gcdMonoid k[X]
  obtain ⟨f, g, hf, hg, hu⟩ := extract_gcd x y
  exact ⟨f, g, (gcd_isUnit_iff f g).1 hu, by linear_combination f * hg - g * hf⟩

end RationalAbcReading.Preliminary.Exchange.ProjectiveScore
