import RationalAbc.ProjectiveScoreBounds
import Mathlib.Algebra.Polynomial.Reverse
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.RingTheory.Coprime.Lemmas

/-!
# Polynomial orders at projective points

Work with an ambient degree D. In the chart at a finite point c,
substitute X + c. In the chart at infinity, reverse the coefficients
through D. Vanishing to order m then has the same test in both charts,
divisibility by X^m. This works even for the zero polynomial.

For distinct points, factor out the required zeros one at a time.
The point at infinity uses up part of the degree budget without
contributing any factor to the product of finite zeros.

Reading edition of Alpöge–Anonymous–Claude, project 11, P.M80790.
-/

open Polynomial
noncomputable section

namespace RationalAbcReading.Preliminary.Exchange.ProjectiveScore

variable {k : Type} [Field k] {ι : Type}

-- Project 11 · P.M80790 · lines 13–21
def chart (b : OnePoint k) (D : ℕ) (q : k[X]) : k[X] := b.elim (reflect D q) fun c => q.comp (X + C c)
def nodeFactor (b : OnePoint k) : k[X] := b.elim 1 fun c => X - C c
/-- Raise the ambient degree by e without changing the chart at b. -/
def degreePadding (b : OnePoint k) (e : ℕ) : k[X] := b.elim (X ^ e) fun _ => 1
def VanishesTo (b : OnePoint k) (D m : ℕ) (q : k[X]) : Prop := X ^ m ∣ chart b D q

theorem chart_infty (D : ℕ) (q : k[X]) : chart OnePoint.infty D q = reflect D q := rfl
theorem chart_coe (c : k) (D : ℕ) (q : k[X]) : chart (c : OnePoint k) D q = q.comp (X + C c) := rfl
theorem nodeFactor_infty : nodeFactor (OnePoint.infty : OnePoint k) = 1 := rfl
theorem nodeFactor_coe (c : k) : nodeFactor (c : OnePoint k) = X - C c := rfl

-- Project 11 · P.M80790 · lines 23–55
theorem chart_zero (b : OnePoint k) (D : ℕ) : chart b D (0 : k[X]) = 0 := by
  induction b using OnePoint.rec with
  | infty => simp [chart_infty]
  | coe c => simp [chart_coe]

theorem chart_sub (b : OnePoint k) (D : ℕ) (p q : k[X]) : chart b D (p - q) = chart b D p - chart b D q := by
  induction b using OnePoint.rec with
  | infty => simp only [chart_infty, reflect_sub]
  | coe c => simp only [chart_coe, sub_comp]

theorem chart_C_mul (b : OnePoint k) (D : ℕ) (a : k) (q : k[X]) : chart b D (C a * q) = C a * chart b D q := by
  induction b using OnePoint.rec with
  | infty => simp only [chart_infty, reflect_C_mul]
  | coe c => simp only [chart_coe, mul_comp, C_comp]

theorem chart_mul (b : OnePoint k) {D E : ℕ} {p q : k[X]} (hp : p.natDegree ≤ D) (hq : q.natDegree ≤ E) :
    chart b (D + E) (p * q) = chart b D p * chart b E q := by
  induction b using OnePoint.rec with
  | infty => exact reflect_mul p q hp hq
  | coe c => simp only [chart_coe, mul_comp]

theorem chart_one (b : OnePoint k) : chart b 0 (1 : k[X]) = 1 := by
  induction b using OnePoint.rec with
  | infty => simp [chart_infty]
  | coe c => simp [chart_coe]

theorem chart_pow_linear (b : OnePoint k) {p : k[X]} (hp : p.natDegree ≤ 1) (m : ℕ) :
    chart b m (p ^ m) = chart b 1 p ^ m := by
  induction m with
  | zero => simp [chart_one]
  | succ m ih =>
    have hm : (p ^ m).natDegree ≤ m := natDegree_pow_le.trans (by nlinarith)
    rw [pow_succ, chart_mul b hm hp, ih, pow_succ]

-- Project 11 · P.M80790 · lines 57–97
theorem nodeFactor_monic (b : OnePoint k) : (nodeFactor b).Monic := by
  induction b using OnePoint.rec with
  | infty => exact monic_one
  | coe c => exact monic_X_sub_C c

theorem nodeFactor_degree (b : OnePoint k) : (nodeFactor b).natDegree ≤ 1 := by
  induction b using OnePoint.rec with
  | infty => simp [nodeFactor_infty]
  | coe c => simp [nodeFactor_coe]

theorem nodeFactor_pow_degree (b : OnePoint k) (m : ℕ) : (nodeFactor b ^ m).natDegree ≤ m :=
  natDegree_pow_le.trans (by have := nodeFactor_degree b; nlinarith)

theorem chart_nodeFactor (b : OnePoint k) : chart b 1 (nodeFactor b) = X := by
  induction b using OnePoint.rec with
  | infty => simp [chart_infty, nodeFactor_infty]
  | coe c => simp [chart_coe, nodeFactor_coe]

theorem degreePadding_degree (b : OnePoint k) (e : ℕ) : (degreePadding b e).natDegree ≤ e := by
  induction b using OnePoint.rec with
  | infty => simp [degreePadding]
  | coe c => simp [degreePadding]

theorem chart_degreePadding (b : OnePoint k) (e : ℕ) : chart b e (degreePadding b e) = 1 := by
  induction b using OnePoint.rec with
  | infty => simp [chart_infty, degreePadding, reflect_monomial]
  | coe c => simp [chart_coe, degreePadding]

theorem coprime_chart_other {b b' : OnePoint k} (h : b ≠ b') : IsCoprime X (chart b' 1 (nodeFactor b)) := by
  rw [(irreducible_X (R := k)).coprime_iff_not_dvd, X_dvd_iff]
  induction b using OnePoint.rec with
  | infty =>
    induction b' using OnePoint.rec with
    | infty => exact absurd rfl h
    | coe c' => simp [chart_coe, nodeFactor_infty]
  | coe c =>
    induction b' using OnePoint.rec with
    | infty => simp [chart_infty, nodeFactor_coe]
    | coe c' =>
      have hc : c' - c ≠ 0 := sub_ne_zero.2 fun e => h (by rw [e])
      simpa [chart_coe, nodeFactor_coe] using hc

-- Project 11 · P.M80790 · lines 99–121
theorem vanishesTo_order_zero (b : OnePoint k) (D : ℕ) (q : k[X]) : VanishesTo b D 0 q := by simp [VanishesTo]

theorem vanishesTo_zero (b : OnePoint k) (D m : ℕ) : VanishesTo b D m (0 : k[X]) := by simp [VanishesTo, chart_zero]

theorem VanishesTo.mono {b : OnePoint k} {D m m' : ℕ} {q : k[X]} (h : VanishesTo b D m q) (hm : m' ≤ m) : VanishesTo b D m' q :=
  (pow_dvd_pow X hm).trans h

theorem VanishesTo.sub {b : OnePoint k} {D m : ℕ} {p q : k[X]} (hp : VanishesTo b D m p) (hq : VanishesTo b D m q) :
    VanishesTo b D m (p - q) := by
  rw [VanishesTo, chart_sub]
  exact dvd_sub hp hq

theorem VanishesTo.const_mul {b : OnePoint k} {D m : ℕ} {q : k[X]} (a : k) (hq : VanishesTo b D m q) : VanishesTo b D m (C a * q) := by
  rw [VanishesTo, chart_C_mul]
  exact Dvd.dvd.mul_left hq _

theorem VanishesTo.mul {b : OnePoint k} {D E m m' : ℕ} {p q : k[X]} (dp : p.natDegree ≤ D) (dq : q.natDegree ≤ E)
    (hp : VanishesTo b D m p) (hq : VanishesTo b E m' q) : VanishesTo b (D + E) (m + m') (p * q) := by
  rw [VanishesTo, chart_mul b dp dq, pow_add]
  exact mul_dvd_mul hp hq

theorem vanishesTo_nodeFactor_pow (b : OnePoint k) (m : ℕ) : VanishesTo b m m (nodeFactor b ^ m) := by
  rw [VanishesTo, chart_pow_linear b (nodeFactor_degree b), chart_nodeFactor]

-- Project 11 · P.M80790 · lines 123–155
/-- For a nonzero polynomial of degree at most D, chart divisibility
means the order at the point is at least the requested multiplicity. -/
theorem vanishesTo_iff_of_ne_zero {b : OnePoint k} {D m : ℕ} {q : k[X]} (h0 : q ≠ 0) (hq : q.natDegree ≤ D) :
    VanishesTo b D m q ↔ m ≤ pointOrder b D q := by
  induction b using OnePoint.rec with
  | infty =>
    change X ^ m ∣ reflect D q ↔ m ≤ D - q.natDegree
    rw [X_pow_dvd_iff]
    constructor
    · intro h
      by_contra hm
      have hc := h (D - q.natDegree) (by omega)
      rw [coeff_reflect, revAt_le (by omega), Nat.sub_sub_self hq] at hc
      exact h0 (leadingCoeff_eq_zero.1 hc)
    · intro h j hj
      rw [coeff_reflect, revAt_le (by omega)]
      exact coeff_eq_zero_of_natDegree_lt (by omega)
  | coe c =>
    change X ^ m ∣ q.comp (X + C c) ↔ m ≤ rootMultiplicity c q
    rw [le_rootMultiplicity_iff h0, X_sub_C_pow_dvd_iff]

theorem vanishesTo_iff {b : OnePoint k} {D m : ℕ} {q : k[X]} (hq : q.natDegree ≤ D) :
    VanishesTo b D m q ↔ q = 0 ∨ m ≤ pointOrder b D q := by
  by_cases h0 : q = 0
  · simp [h0, vanishesTo_zero]
  · simp [h0, vanishesTo_iff_of_ne_zero h0 hq]

theorem pointOrder_mul (b : OnePoint k) {D E : ℕ} {p q : k[X]} (dp : p.natDegree ≤ D) (dq : q.natDegree ≤ E)
    (hp : p ≠ 0) (hq : q ≠ 0) : pointOrder b (D + E) (p * q) = pointOrder b D p + pointOrder b E q := by
  induction b using OnePoint.rec with
  | infty =>
    change D + E - (p * q).natDegree = D - p.natDegree + (E - q.natDegree)
    rw [natDegree_mul hp hq]
    omega
  | coe c => exact rootMultiplicity_mul (mul_ne_zero hp hq)

-- Project 11 · P.M80790 · lines 157–167
/-- Match the first surviving coefficient to gain one more order. -/
theorem VanishesTo.cancel_leading {b : OnePoint k} {D m : ℕ} {p q : k[X]} (hp : VanishesTo b D m p) (hq : VanishesTo b D m q)
    (hp' : ¬ VanishesTo b D (m + 1) p) : ∃ a : k, VanishesTo b D (m + 1) (q - C a * p) := by
  obtain ⟨p₁, ep⟩ := hp
  obtain ⟨q₁, eq⟩ := hq
  have h1 : p₁.coeff 0 ≠ 0 := fun h => hp' (by
    rw [VanishesTo, ep, pow_succ]
    exact mul_dvd_mul_left _ (X_dvd_iff.2 h))
  refine ⟨q₁.coeff 0 / p₁.coeff 0, ?_⟩
  rw [VanishesTo, chart_sub, chart_C_mul, ep, eq, pow_succ, mul_left_comm, ← mul_sub]
  refine mul_dvd_mul_left _ (X_dvd_iff.2 ?_)
  rw [coeff_sub, coeff_C_mul, div_mul_cancel₀ _ h1, sub_self]

-- Project 11 · P.M80790 · lines 169–186
theorem VanishesTo.factor {b : OnePoint k} {D m : ℕ} {q : k[X]} (h : VanishesTo b D m q) (h0 : q ≠ 0)
    (hq : q.natDegree ≤ D) : ∃ (e : ℕ) (r : k[X]), D = m + e ∧ r.natDegree ≤ e ∧ q = nodeFactor b ^ m * r := by
  rw [vanishesTo_iff_of_ne_zero h0 hq] at h
  induction b using OnePoint.rec with
  | infty =>
    change m ≤ D - q.natDegree at h
    exact ⟨D - m, q, by omega, by omega, by simp [nodeFactor_infty]⟩
  | coe c =>
    obtain ⟨r, hr⟩ := (le_rootMultiplicity_iff h0).1 h
    have hr0 : r ≠ 0 := fun e => h0 (by rw [hr, e, mul_zero])
    have hd : q.natDegree = m + r.natDegree := by
      rw [hr, natDegree_mul (pow_ne_zero _ (X_sub_C_ne_zero c)) hr0, natDegree_pow, natDegree_X_sub_C, mul_one]
    exact ⟨D - m, r, by omega, by omega, hr⟩

theorem VanishesTo.cancel_other {b b' : OnePoint k} (hb : b ≠ b') {m e m' : ℕ} {r : k[X]} (hr : r.natDegree ≤ e)
    (h : VanishesTo b' (m + e) m' (nodeFactor b ^ m * r)) : VanishesTo b' e m' r := by
  rw [VanishesTo, chart_mul b' (nodeFactor_pow_degree b m) hr, chart_pow_linear b' (nodeFactor_degree b)] at h
  exact (coprime_chart_other hb).pow.dvd_of_dvd_mul_left h

-- Project 11 · P.M80790 · lines 188–209
def nodeProduct (m : ι → ℕ) (N : Finset ι) (b : ι → OnePoint k) : k[X] := ∏ v ∈ N, nodeFactor (b v) ^ m v

theorem nodeProduct_ne_zero (m : ι → ℕ) (N : Finset ι) (b : ι → OnePoint k) : nodeProduct m N b ≠ 0 :=
  Finset.prod_ne_zero_iff.2 fun v _ => pow_ne_zero _ (nodeFactor_monic (b v)).ne_zero

theorem nodeProduct_degree (m : ι → ℕ) (N : Finset ι) (b : ι → OnePoint k) :
    (nodeProduct m N b).natDegree ≤ ∑ v ∈ N, m v :=
  (natDegree_prod_le _ _).trans (Finset.sum_le_sum fun v _ => nodeFactor_pow_degree (b v) (m v))

theorem nodeProduct_even (n : ι → ℕ) (N : Finset ι) (b : ι → OnePoint k) :
    nodeProduct (fun v => 2 * n v) N b = finiteModulus n N b := by
  refine Finset.prod_congr rfl fun v _ => ?_
  induction b v using OnePoint.rec with
  | infty => simp [nodeFactor_infty]
  | coe c => simp [nodeFactor_coe]

theorem vanishesTo_nodeProduct (m : ι → ℕ) {N : Finset ι} (b : ι → OnePoint k) {v : ι} (hv : v ∈ N) :
    VanishesTo (b v) (∑ w ∈ N, m w) (m v) (nodeProduct m N b) := by
  classical
  rw [nodeProduct, ← Finset.mul_prod_erase N _ hv, ← Finset.add_sum_erase N _ hv]
  exact VanishesTo.mul (m' := 0) (nodeFactor_pow_degree _ _) (nodeProduct_degree m (N.erase v) b) (vanishesTo_nodeFactor_pow _ _)
    (vanishesTo_order_zero _ _ _)

-- Project 11 · P.M80790 · lines 211–224
/-- Remove the prescribed zeros and account for the degree left over. -/
theorem factor_nodes (m : ι → ℕ) (b : ι → OnePoint k) (N : Finset ι) (hb : Set.InjOn b N) {D : ℕ}
    {q : k[X]} (h0 : q ≠ 0) (hq : q.natDegree ≤ D) (h : ∀ v ∈ N, VanishesTo (b v) D (m v) q) :
    ∃ (e : ℕ) (r : k[X]), D = ∑ v ∈ N, m v + e ∧ r.natDegree ≤ e ∧ q = nodeProduct m N b * r := by
  classical
  induction N using Finset.induction_on generalizing D q with
  | empty => exact ⟨D, q, by simp, hq, by simp [nodeProduct]⟩
  | insert v N hv ih =>
    obtain ⟨e, r, rfl, hr, rfl⟩ := (h v (Finset.mem_insert_self v N)).factor h0 hq
    have distinct : ∀ w ∈ N, b v ≠ b w := fun w hw e =>
      hv (hb (by simp) (by simp [hw]) e ▸ hw)
    obtain ⟨e', r', rfl, hr', rfl⟩ := ih (hb.mono (by simp)) (right_ne_zero_of_mul h0) hr
      fun w hw => (h w (Finset.mem_insert_of_mem hw)).cancel_other (distinct w hw) hr
    refine ⟨e', r', by rw [Finset.sum_insert hv, add_assoc], hr', ?_⟩
    rw [nodeProduct, nodeProduct, Finset.prod_insert hv, mul_assoc]

end RationalAbcReading.Preliminary.Exchange.ProjectiveScore
