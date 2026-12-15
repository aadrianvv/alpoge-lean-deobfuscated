import RationalAbc.LocalOrders
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

/-!
# Two independent pairs satisfying projective interpolation conditions

At node b v both pairs should agree with target l v to order m v.
The determinant must contain the product of the required factors.
Thus two independent pairs have ambient degrees adding up to at
least the total prescribed order, provided the nodes are distinct.

For existence at equality, raise the order at one node by one.
One pair pays a single degree. The other pair already satisfies
the new condition or can be made to satisfy it by cancellation.
This gives an induction on the total order. Finally normalize the
remaining nonzero constant in the determinant.

Reading edition of Alpöge–Anonymous–Claude, project 11, P.M15191.
-/

open Polynomial
noncomputable section

namespace RationalAbcReading.Preliminary.Exchange.ProjectiveScore

variable {k : Type} [Field k] {ι : Type}

-- Project 11 · P.M15191 · lines 13–16
structure Interpolates (m : ι → ℕ) (N : Finset ι) (b l : ι → OnePoint k) (D : ℕ) (x y : k[X]) : Prop where
  left_degree : x.natDegree ≤ D
  right_degree : y.natDegree ≤ D
  vanishes : ∀ v ∈ N, VanishesTo (b v) D (m v) (targetEquation (l v) x y)

-- Project 11 · P.M15191 · lines 18–55
/-- A complementary linear form for each target. Its determinant
with the target equation is one, even at infinity. -/
def complement (l : OnePoint k) (x y : k[X]) : k[X] := l.elim (-y) fun _ => x

theorem targetEquation_mul (l : OnePoint k) (c x y : k[X]) : targetEquation l (c * x) (c * y) = c * targetEquation l x y := by
  induction l using OnePoint.rec with
  | infty => rfl
  | coe v =>
    change c * y - C v * (c * x) = c * (y - C v * x)
    ring

theorem targetEquation_sub (l : OnePoint k) (x y x' y' : k[X]) :
    targetEquation l (x - x') (y - y') = targetEquation l x y - targetEquation l x' y' := by
  induction l using OnePoint.rec with
  | infty => rfl
  | coe v =>
    change y - y' - C v * (x - x') = y - C v * x - (y' - C v * x')
    ring

theorem targetEquation_degree_le (l : OnePoint k) {D : ℕ} {x y : k[X]} (hx : x.natDegree ≤ D) (hy : y.natDegree ≤ D) :
    (targetEquation l x y).natDegree ≤ D := by
  induction l using OnePoint.rec with
  | infty => exact hx
  | coe v => exact (natDegree_sub_le _ _).trans (max_le hy ((natDegree_C_mul_le _ _).trans hx))

theorem complement_degree_le (l : OnePoint k) {D : ℕ} {x y : k[X]} (hx : x.natDegree ≤ D) (hy : y.natDegree ≤ D) :
    (complement l x y).natDegree ≤ D := by
  induction l using OnePoint.rec with
  | infty => exact (natDegree_neg y).trans_le hy
  | coe v => exact hx

theorem determinant_eq (l : OnePoint k) (x y x' y' : k[X]) :
    x * y' - y * x' = complement l x y * targetEquation l x' y' - targetEquation l x y * complement l x' y' := by
  induction l using OnePoint.rec with
  | infty =>
    change _ = -y * x' - x * -y'
    ring
  | coe v =>
    change _ = x * (y' - C v * x') - (y - C v * x) * x'
    ring

variable {m : ι → ℕ} {N : Finset ι} {b l : ι → OnePoint k} {D D' : ℕ} {x y x' y' : k[X]}

-- Project 11 · P.M15191 · lines 59–81
theorem meetsOrders_iff {n : ι → ℕ} : MeetsOrders n N b l D x y ↔ Interpolates (fun v => 2 * n v) N b l D x y :=
  ⟨fun h => ⟨h.1, h.2.1, fun v hv => (vanishesTo_iff (targetEquation_degree_le _ h.1 h.2.1)).2 (h.2.2 v hv)⟩,
    fun h => ⟨h.left_degree, h.right_degree, fun v hv => (vanishesTo_iff (targetEquation_degree_le _ h.left_degree h.right_degree)).1 (h.vanishes v hv)⟩⟩

theorem Interpolates.target_degree (h : Interpolates m N b l D x y) (v : ι) : (targetEquation (l v) x y).natDegree ≤ D := targetEquation_degree_le _ h.left_degree h.right_degree

theorem Interpolates.mul {m' : ι → ℕ} (h : Interpolates m N b l D x y) {E : ℕ} {c : k[X]} (hc : c.natDegree ≤ E) {e : ι → ℕ}
    (he : ∀ v ∈ N, VanishesTo (b v) E (e v) c) (hm : ∀ v ∈ N, m' v ≤ e v + m v) :
    Interpolates m' N b l (E + D) (c * x) (c * y) :=
  ⟨natDegree_mul_le.trans (add_le_add hc h.left_degree), natDegree_mul_le.trans (add_le_add hc h.right_degree), fun v hv => by
    rw [targetEquation_mul]
    exact (VanishesTo.mul hc (h.target_degree v) (he v hv) (h.vanishes v hv)).mono (hm v hv)⟩

theorem Interpolates.const_mul (h : Interpolates m N b l D x y) (a : k) : Interpolates m N b l D (C a * x) (C a * y) :=
  ⟨(natDegree_C_mul_le _ _).trans h.left_degree, (natDegree_C_mul_le _ _).trans h.right_degree, fun v hv => by
    rw [targetEquation_mul]
    exact (h.vanishes v hv).const_mul a⟩

theorem Interpolates.sub (h : Interpolates m N b l D x y) (h' : Interpolates m N b l D x' y') : Interpolates m N b l D (x - x') (y - y') :=
  ⟨(natDegree_sub_le _ _).trans (max_le h.left_degree h'.left_degree), (natDegree_sub_le _ _).trans (max_le h.right_degree h'.right_degree),
    fun v hv => by
      rw [targetEquation_sub]
      exact (h.vanishes v hv).sub (h'.vanishes v hv)⟩

-- Project 11 · P.M15191 · lines 83–97
/-- At every node, both summands of the determinant in target coordinates
contain the required power of the local parameter. -/
theorem Interpolates.factor_det (hb : Set.InjOn b N) (h : Interpolates m N b l D x y) (h' : Interpolates m N b l D' x' y')
    (hd : x * y' - y * x' ≠ 0) : ∃ (e : ℕ) (r : k[X]), D + D' = ∑ v ∈ N, m v + e ∧ r.natDegree ≤ e ∧
      x * y' - y * x' = nodeProduct m N b * r := by
  refine factor_nodes m b N hb hd ((natDegree_sub_le _ _).trans (max_le
    (natDegree_mul_le.trans (add_le_add h.left_degree h'.right_degree)) (natDegree_mul_le.trans (add_le_add h.right_degree h'.left_degree))))
    fun v hv => ?_
  rw [determinant_eq (l v)]
  refine VanishesTo.sub ?_ ?_
  · simpa using VanishesTo.mul (complement_degree_le (l v) h.left_degree h.right_degree) (h'.target_degree v) (vanishesTo_order_zero _ _ _) (h'.vanishes v hv)
  · exact VanishesTo.mul (m' := 0) (h.target_degree v) (complement_degree_le (l v) h'.left_degree h'.right_degree) (h.vanishes v hv) (vanishesTo_order_zero _ _ _)

theorem Interpolates.degree_sum_ge (hb : Set.InjOn b N) (h : Interpolates m N b l D x y) (h' : Interpolates m N b l D' x' y')
    (hd : x * y' - y * x' ≠ 0) : ∑ v ∈ N, m v ≤ D + D' := by
  obtain ⟨e, -, he, -⟩ := h.factor_det hb h' hd
  omega

section Step
variable [DecidableEq ι] {v : ι}

-- Project 11 · P.M15191 · lines 102–116
theorem Interpolates.raise_order (h : Interpolates m N b l D x y) (hnext : VanishesTo (b v) D (m v + 1) (targetEquation (l v) x y)) :
    Interpolates (m + Pi.single v 1) N b l D x y :=
  ⟨h.left_degree, h.right_degree, fun w hw => by
    by_cases e : w = v
    · subst e
      simpa using hnext
    · simpa [e] using h.vanishes w hw⟩

theorem Interpolates.mul_nodeFactor (h : Interpolates m N b l D x y) (v : ι) :
    Interpolates (m + Pi.single v 1) N b l (1 + D) (nodeFactor (b v) * x) (nodeFactor (b v) * y) := by
  refine h.mul (nodeFactor_degree (b v)) (e := Pi.single v 1) (fun w _ => ?_) fun w _ => by simp [add_comm]
  by_cases e : w = v
  · subst e
    simpa using vanishesTo_nodeFactor_pow (b w) 1
  · simpa [e] using vanishesTo_order_zero _ _ _

-- Project 11 · P.M15191 · lines 118–135
/-- Raise one prescribed order at cost one in the sum of degrees. -/
theorem Interpolates.extend_one (h : Interpolates m N b l D x y) (h' : Interpolates m N b l D' x' y') (hD : D ≤ D') (hd : x * y' - y * x' ≠ 0)
    (hv : v ∈ N) : ∃ (E E' : ℕ) (z w z' w' : k[X]), E + E' = D + D' + 1 ∧ Interpolates (m + Pi.single v 1) N b l E z w ∧
      Interpolates (m + Pi.single v 1) N b l E' z' w' ∧ z * w' - w * z' ≠ 0 := by
  have hl : nodeFactor (b v) * (x * y' - y * x') ≠ 0 := mul_ne_zero (nodeFactor_monic _).ne_zero hd
  -- If the lower-degree pair already works, multiply the other pair by the node factor.
  by_cases hx : VanishesTo (b v) D (m v + 1) (targetEquation (l v) x y)
  · refine ⟨D, 1 + D', _, _, _, _, by omega, h.raise_order hx, h'.mul_nodeFactor v, fun e => hl ?_⟩
    rw [← e]
    ring
  · obtain ⟨e, rfl⟩ : ∃ e, D' = e + D := ⟨D' - D, by omega⟩
    -- Pad to the larger degree, cancel the first nonzero local coefficient
    -- in the second pair, and multiply the first by the node factor.
    have hu : Interpolates m N b l (e + D) (degreePadding (b v) e * x) (degreePadding (b v) e * y) :=
      h.mul (degreePadding_degree _ _) (e := 0) (fun w _ => vanishesTo_order_zero _ _ _) fun w _ => by simp
    have hu' : ¬ VanishesTo (b v) (e + D) (m v + 1) (targetEquation (l v) (degreePadding (b v) e * x) (degreePadding (b v) e * y)) := by
      rwa [targetEquation_mul, VanishesTo, chart_mul _ (degreePadding_degree _ _) (h.target_degree v), chart_degreePadding, one_mul]
    obtain ⟨a, ha⟩ := (hu.vanishes v hv).cancel_leading (h'.vanishes v hv) hu'
    rw [← targetEquation_mul, ← targetEquation_sub] at ha
    refine ⟨1 + D, e + D, _, _, _, _, by omega, h.mul_nodeFactor v, (h'.sub (hu.const_mul a)).raise_order ha, fun e => hl ?_⟩
    rw [← e]
    ring

end Step

-- Project 11 · P.M15191 · lines 139–146
theorem Interpolates.order (h : Interpolates m N b l D x y) (h' : Interpolates m N b l D' x' y') (hd : x * y' - y * x' ≠ 0) :
    ∃ (E E' : ℕ) (z w z' w' : k[X]), E ≤ E' ∧ E + E' = D + D' ∧ Interpolates m N b l E z w ∧ Interpolates m N b l E' z' w' ∧
      z * w' - w * z' ≠ 0 := by
  rcases le_total D D' with hD | hD
  · exact ⟨D, D', x, y, x', y', hD, rfl, h, h', hd⟩
  · refine ⟨D', D, x', y', x, y, hD, add_comm _ _, h', h, fun e => hd ?_⟩
    rw [← neg_eq_zero, ← e]
    ring

-- Project 11 · P.M15191 · lines 148–174
theorem exists_independent (m : ι → ℕ) (N : Finset ι) (b l : ι → OnePoint k) :
    ∃ (D D' : ℕ) (x y x' y' : k[X]), D ≤ D' ∧ D + D' = ∑ v ∈ N, m v ∧ Interpolates m N b l D x y ∧ Interpolates m N b l D' x' y' ∧
      x * y' - y * x' ≠ 0 := by
  classical
  induction hs : ∑ v ∈ N, m v generalizing m with
  | zero =>
    have hm : ∀ v ∈ N, m v = 0 := Finset.sum_eq_zero_iff.1 hs
    refine ⟨0, 0, 1, 0, 0, 1, le_rfl, rfl, ⟨by simp, by simp, fun v hv => ?_⟩, ⟨by simp, by simp, fun v hv => ?_⟩,
      by simp⟩
    all_goals
      rw [hm v hv]
      exact vanishesTo_order_zero _ _ _
  | succ s ih =>
    obtain ⟨v, hv, hm⟩ : ∃ v ∈ N, m v ≠ 0 := Finset.exists_ne_zero_of_sum_ne_zero (by omega)
    obtain ⟨m', rfl⟩ : ∃ m' : ι → ℕ, m = m' + Pi.single v 1 := by
      refine ⟨m - Pi.single v 1, funext fun w => ?_⟩
      by_cases e : w = v
      · subst e
        simp only [Pi.add_apply, Pi.sub_apply, Pi.single_eq_same]
        omega
      · simp [e]
    have hs' : ∑ w ∈ N, m' w = s := by
      simpa [Finset.sum_add_distrib, Finset.sum_pi_single', hv] using hs
    obtain ⟨D, D', x, y, x', y', hD, hsum, h, h', hd⟩ := ih m' hs'
    obtain ⟨E, E', z, w, z', w', hE, g, g', det_ne⟩ := h.extend_one h' hD hd hv
    obtain ⟨F, F', p, q, p', q', hF, hF', f, f', fd⟩ := g.order g' det_ne
    exact ⟨F, F', p, q, p', q', hF, by omega, f, f', fd⟩

-- Project 11 · P.M15191 · lines 176–186
/-- At equality there is no degree left for a nonconstant factor.
Normalize the second pair to get the exact determinant. -/
theorem exists_basis (m : ι → ℕ) (N : Finset ι) (b l : ι → OnePoint k) (hb : Set.InjOn b N) :
    ∃ (D D' : ℕ) (x y x' y' : k[X]), D ≤ D' ∧ D + D' = ∑ v ∈ N, m v ∧ Interpolates m N b l D x y ∧ Interpolates m N b l D' x' y' ∧
      x * y' - y * x' = nodeProduct m N b := by
  obtain ⟨D, D', x, y, x', y', hD, hsum, h, h', hd⟩ := exists_independent m N b l
  obtain ⟨e, r, he, hr, factorization⟩ := h.factor_det hb h' hd
  obtain ⟨c, rfl⟩ : ∃ c, C c = r := natDegree_eq_zero.1 (by omega)
  have hc : c ≠ 0 := fun e => hd (by rw [factorization, e, C_0, mul_zero])
  refine ⟨D, D', x, y, C c⁻¹ * x', C c⁻¹ * y', hD, hsum, h, h'.const_mul _, ?_⟩
  calc x * (C c⁻¹ * y') - y * (C c⁻¹ * x') = C c⁻¹ * (x * y' - y * x') := by ring
    _ = nodeProduct m N b * C (c * c⁻¹) := by rw [factorization, C_mul]; ring
    _ = nodeProduct m N b := by rw [mul_inv_cancel₀ hc, C_1, mul_one]

end RationalAbcReading.Preliminary.Exchange.ProjectiveScore
