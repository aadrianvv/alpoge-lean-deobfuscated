module

public import Mathlib.Analysis.Calculus.LogDeriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Topology.Algebra.InfiniteSum.Real
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Finite Euler corrections

A single factor is controlled by the norm of its perturbation of 1.
For the logarithmic derivative, first expand the geometric series of each
factor, then use absolute summability to combine the finitely many fibres.
-/

namespace FiniteEulerCorrectionTeaching

-- project-zeros · P.M38486 · lines 11–12 · adapted
noncomputable def correctionProduct {ι : Type} (S : Finset ι) (N : ι → ℕ)
    (a : ι → ℂ) (s : ℂ) : ℂ :=
  ∏ i ∈ S, (1 - a i * (N i : ℂ) ^ (-s))

-- project-zeros · P.M38486 · lines 16–37 · adapted
private theorem perturbationNormBound {n : ℕ} (size : 2 ≤ n) {a : ℂ} (unitBound : ‖a‖ ≤ 1)
    (s : ℂ) : ‖a * (n : ℂ) ^ (-s)‖ ≤ (n : ℝ) ^ (-s.re) := by
  rw [norm_mul, Complex.norm_natCast_cpow_of_pos (by omega), Complex.neg_re]
  exact mul_le_of_le_one_left (by positivity) unitBound

private theorem decayStrictlyBelowOne {n : ℕ} (size : 2 ≤ n) {u : ℝ} (uPositive : 0 < u) :
    (n : ℝ) ^ (-u) < 1 := by
  apply Real.rpow_lt_one_of_one_lt_of_neg
  · exact_mod_cast (show 1 < n by omega)
  · exact neg_neg_of_pos uPositive

private theorem decayAtMostQuarter {n : ℕ} (size : 2 ≤ n) {u : ℝ} (uGeTwo : 2 ≤ u) :
    (n : ℝ) ^ (-u) ≤ 1 / 4 := by
  have castGeTwo : (2 : ℝ) ≤ n := by exact_mod_cast size
  calc
    (n : ℝ) ^ (-u) ≤ (n : ℝ) ^ (-(2 : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith) (neg_le_neg uGeTwo)
    _ = ((n : ℝ) ^ 2)⁻¹ := by rw [Real.rpow_neg (by positivity), Real.rpow_two]
    _ ≤ 1 / 4 := by
      rw [one_div]
      exact inv_anti₀ (by norm_num) (by nlinarith)

private theorem factorNonzero {n : ℕ} (size : 2 ≤ n) {a : ℂ} (unitBound : ‖a‖ ≤ 1)
    {s : ℂ} (hs : 0 < s.re) : 1 - a * (n : ℂ) ^ (-s) ≠ 0 := by
  have perturbationSmall :=
    (perturbationNormBound size unitBound s).trans_lt (decayStrictlyBelowOne size hs)
  intro factorZero
  rw [← sub_eq_zero.mp factorZero, norm_one] at perturbationSmall
  exact (lt_irrefl 1) perturbationSmall

-- project-zeros · P.M38486 · lines 94–100 · adapted
private theorem factorHasDerivative {n : ℕ} (size : 2 ≤ n) (a s : ℂ) :
    HasDerivAt (fun z : ℂ => 1 - a * (n : ℂ) ^ (-z))
      (a * (n : ℂ) ^ (-s) * Complex.log (n : ℂ)) s := by
  have baseNonzero : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have derivative :=
    (((hasDerivAt_neg s).const_cpow (c := (n : ℂ)) (Or.inl baseNonzero)).const_mul a).const_sub 1
  -- Subtracting the perturbation cancels the minus sign from differentiating -z.
  convert derivative using 1
  ring

variable {ι : Type} (S : Finset ι) (N : ι → ℕ) (a : ι → ℂ)

-- project-zeros · P.M38486 · lines 39–45 · adapted
theorem correctionDifferentiable (size : ∀ i ∈ S, 2 ≤ N i) :
    Differentiable ℂ (correctionProduct S N a) := by
  exact Differentiable.fun_finsetProd fun i hi s => (factorHasDerivative (size i hi) (a i) s).differentiableAt

-- project-zeros · P.M38486 · lines 47–51 · adapted
theorem correctionNonzero (size : ∀ i ∈ S, 2 ≤ N i) (unitBound : ∀ i ∈ S, ‖a i‖ ≤ 1)
    {s : ℂ} (hs : 0 < s.re) : correctionProduct S N a s ≠ 0 := by
  exact Finset.prod_ne_zero_iff.mpr fun i hi => factorNonzero (size i hi) (unitBound i hi) hs

-- project-zeros · P.M38486 · lines 53–67 · adapted
theorem correctionBounded (size : ∀ i ∈ S, 2 ≤ N i) (unitBound : ∀ i ∈ S, ‖a i‖ ≤ 1) :
    ∃ C : ℝ, ∀ s : ℂ, 0 ≤ s.re → ‖correctionProduct S N a s‖ ≤ C := by
  refine ⟨2 ^ S.card, fun s hs => ?_⟩
  have factorNormLeTwo (i : ι) (hi : i ∈ S) : ‖1 - a i * (N i : ℂ) ^ (-s)‖ ≤ 2 := by
    have baseGeOne : (1 : ℝ) ≤ N i := by
      exact_mod_cast (show 1 ≤ N i from (by decide : 1 ≤ 2).trans (size i hi))
    have decayLeOne : (N i : ℝ) ^ (-s.re) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos baseGeOne (neg_nonpos.mpr hs)
    have perturbation := (perturbationNormBound (size i hi) (unitBound i hi) s).trans decayLeOne
    calc
      ‖1 - a i * (N i : ℂ) ^ (-s)‖ ≤ ‖(1 : ℂ)‖ + ‖a i * (N i : ℂ) ^ (-s)‖ := norm_sub_le _ _
      _ ≤ 2 := by rw [norm_one]; linarith
  rw [correctionProduct, norm_prod, ← Finset.prod_const]
  exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) factorNormLeTwo

-- project-zeros · P.M38486 · lines 69–81 · adapted
theorem correctionBoundedBelow (size : ∀ i ∈ S, 2 ≤ N i) (unitBound : ∀ i ∈ S, ‖a i‖ ≤ 1) :
    ∃ c : ℝ, 0 < c ∧ ∀ s : ℂ, 2 ≤ s.re → c ≤ ‖correctionProduct S N a s‖ := by
  refine ⟨(3 / 4) ^ S.card, by positivity, fun s hs => ?_⟩
  have factorNormGeThreeQuarters (i : ι) (hi : i ∈ S) :
      (3 / 4 : ℝ) ≤ ‖1 - a i * (N i : ℂ) ^ (-s)‖ := by
    have perturbation := (perturbationNormBound (size i hi) (unitBound i hi) s).trans
      (decayAtMostQuarter (size i hi) hs)
    have reverseTriangle := norm_sub_norm_le (1 : ℂ) (a i * (N i : ℂ) ^ (-s))
    rw [norm_one] at reverseTriangle
    linarith
  rw [correctionProduct, norm_prod, ← Finset.prod_const]
  exact Finset.prod_le_prod₀ (fun _ _ => by norm_num) factorNormGeThreeQuarters

-- project-zeros · P.M38486 · lines 94–107 · adapted
private theorem correctionLogDerivative (size : ∀ i ∈ S, 2 ≤ N i)
    (unitBound : ∀ i ∈ S, ‖a i‖ ≤ 1) {s : ℂ} (hs : 0 < s.re) :
    deriv (correctionProduct S N a) s / correctionProduct S N a s =
      ∑ i ∈ S, a i * (N i : ℂ) ^ (-s) * Complex.log (N i : ℂ) /
        (1 - a i * (N i : ℂ) ^ (-s)) := by
  rw [← logDeriv_apply]
  have pointwiseProduct :
      correctionProduct S N a = ∏ i ∈ S, (fun z : ℂ => 1 - a i * (N i : ℂ) ^ (-z)) := by
    funext z
    simp only [correctionProduct, Finset.prod_apply]
  rw [pointwiseProduct, logDeriv_prod
    (fun i hi => factorNonzero (size i hi) (unitBound i hi) hs)
    (fun i hi => (factorHasDerivative (size i hi) (a i) s).differentiableAt)]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [logDeriv_apply, (factorHasDerivative (size i hi) (a i) s).deriv]

-- project-zeros · P.M38486 · lines 108–120 · adapted
private noncomputable def primePowerTerm (n : ℕ) (a s : ℂ) (j : ℕ) : ℂ :=
  a ^ (j + 1) * Complex.log (n : ℂ) * (n : ℂ) ^ (-(((j : ℂ) + 1) * s))

private theorem factorSeries {n : ℕ} (size : 2 ≤ n) {a : ℂ} (unitBound : ‖a‖ ≤ 1)
    {s : ℂ} (hs : 0 < s.re) :
    HasSum (primePowerTerm n a s) (a * (n : ℂ) ^ (-s) * Complex.log (n : ℂ) /
      (1 - a * (n : ℂ) ^ (-s))) ∧ Summable (fun j => ‖primePowerTerm n a s j‖) := by
  let x := a * (n : ℂ) ^ (-s)
  have normLtOne : ‖x‖ < 1 :=
    (perturbationNormBound size unitBound s).trans_lt (decayStrictlyBelowOne size hs)
  have termAsGeometric (j : ℕ) :
      primePowerTerm n a s j = (x * Complex.log (n : ℂ)) * x ^ j := by
    have exponentIdentity : -(((j : ℂ) + 1) * s) = ((j + 1 : ℕ) : ℂ) * (-s) := by
      push_cast
      ring
    rw [primePowerTerm, exponentIdentity, Complex.cpow_nat_mul]
    simp only [x, mul_pow, pow_succ]
    ring
  constructor
  · have termsMatch : primePowerTerm n a s =
        fun j => (x * Complex.log (n : ℂ)) * x ^ j := funext termAsGeometric
    rw [termsMatch, div_eq_mul_inv]
    exact (hasSum_geometric_of_norm_lt_one normLtOne).mul_left (x * Complex.log (n : ℂ))
  · simpa only [termAsGeometric, norm_mul, norm_pow] using
      (summable_geometric_of_lt_one (norm_nonneg x) normLtOne).mul_left
        (‖x‖ * ‖Complex.log (n : ℂ)‖)

-- project-zeros · P.M38486 · lines 121–137 · adapted
/-- Combine the absolutely summable fibres without extending each one by zero. -/
private theorem hasSumOfFiniteFibres {I : Type} [Fintype I] {f : I × ℕ → ℂ} {value : I → ℂ}
    (fibres : ∀ i, HasSum (fun j => f (i, j)) (value i))
    (absoluteFibres : ∀ i, Summable (fun j => ‖f (i, j)‖)) :
    HasSum f (∑ i, value i) := by
  have absolute : Summable (fun ij => ‖f ij‖) :=
    (summable_prod_of_nonneg (fun ij => norm_nonneg (f ij))).2
      ⟨absoluteFibres, (hasSum_fintype _).summable⟩
  have summableTerms := Summable.of_norm_bounded absolute (fun ij => le_rfl (a := ‖f ij‖))
  have sumEquals : (∑' ij, f ij) = ∑ i, value i := by
    rw [summableTerms.tsum_prod, tsum_fintype]
    exact Finset.sum_congr rfl fun i _ => (fibres i).tsum_eq
  exact sumEquals ▸ summableTerms.hasSum

-- project-zeros · P.M38486 · lines 83–137 · adapted
/-- The factor logarithmic derivatives expand into geometric series with positive power index. -/
theorem correctionLogDerivativeHasSum (size : ∀ i ∈ S, 2 ≤ N i)
    (unitBound : ∀ i ∈ S, ‖a i‖ ≤ 1) {s : ℂ} (hs : 0 < s.re) :
    HasSum (fun ij : S × ℕ => a ij.1 ^ (ij.2 + 1) * Complex.log (N ij.1 : ℂ) *
        (N ij.1 : ℂ) ^ (-(((ij.2 : ℂ) + 1) * s)))
      (deriv (correctionProduct S N a) s / correctionProduct S N a s) := by
  classical
  rw [correctionLogDerivative S N a size unitBound hs, ← Finset.sum_coe_sort S]
  exact hasSumOfFiniteFibres
    (fun i => (factorSeries (size i i.2) (unitBound i i.2) hs).1)
    (fun i => (factorSeries (size i i.2) (unitBound i i.2) hs).2)

end FiniteEulerCorrectionTeaching
