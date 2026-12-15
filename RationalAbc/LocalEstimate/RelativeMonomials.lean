import RationalAbc.LocalEstimate.RelativeDuality

/-!
# How a Witt monomial moves a grid block

Project 11, P.M76083. Reading of Alpöge–Anonymous–Claude.
Every nonzero block of a monomial action records two facts. The
weighted degree increases by the dual weight of the monomial for
every choice of slot weights. The sum of the unweighted coordinates
increases by at least the ordinary degree. The second fact makes
a polynomial with zero constant term act nilpotently, since the
grid projections have finite support. Subtract one to obtain the
unit criterion for polynomials with constant term one.

In supported_of_shift, orthogonality removes every output block
whose index is different from the predicted shift.
-/

noncomputable section
namespace RationalAbcReading.LocalGeometry
namespace PrimeGeometry.Estimates
open LinearSystems.Coordinates.GaussianGrid (PrimeFieldClosure)
open LinearSystems.Coordinates.WittCoordinates (WittMultiIndex Coordinate CoordPolynomial dualIndexWeight)
open LinearSystems.Coordinates.WittCoordinates.WeightSums (real_weight_eq_sum dualWeight_add dualWeight_single)

section Degrees
variable {p : ℕ} {ι : Type} [Fintype ι] {dep : ι → ℕ}

private theorem gridWeight_add (ω : ι → ℝ) (t s : Coordinate dep → ℕ) :
    weightedCoordinateSum p ω (t + s) = weightedCoordinateSum p ω t + weightedCoordinateSum p ω s := by
  simp only [weightedCoordinateSum, coordinateWeight, Pi.add_apply, Nat.cast_add, add_div, mul_add,
    Finset.sum_add_distrib]

private theorem gridWeight_finsupp (ω : ι → ℝ) (s : WittMultiIndex dep) :
    weightedCoordinateSum p ω s = dualIndexWeight p ω s := by
  rw [dualIndexWeight, real_weight_eq_sum]
  refine Finset.sum_congr rfl fun β _ => ?_
  rw [coordinateWeight]
  ring

variable (p) in
private def MonomialShift (a : WittMultiIndex dep) (t u : Coordinate dep → ℕ) : Prop :=
  (∀ ω : ι → ℝ, weightedCoordinateSum p ω u = weightedCoordinateSum p ω t + dualIndexWeight p ω a) ∧
    ∑ β, t β + ∑ β, a β ≤ ∑ β, u β

private theorem monomialShift_add {a b : WittMultiIndex dep} {t e u : Coordinate dep → ℕ} (hb : MonomialShift p b t e)
    (ha : MonomialShift p a e u) : MonomialShift p (a + b) t u := by
  refine ⟨fun ω => ?_, ?_⟩
  · rw [ha.1, hb.1, dualWeight_add]
    ring
  · have hsum : ∑ β, (a + b) β = ∑ β, a β + ∑ β, b β := by
      simp only [Finsupp.add_apply, Finset.sum_add_distrib]
    have := hb.2
    have := ha.2
    omega

private theorem monomialShift_self (t : Coordinate dep → ℕ) (s : WittMultiIndex dep) : MonomialShift p s t (t + s) := by
  refine ⟨fun ω => by rw [gridWeight_add, gridWeight_finsupp], ?_⟩
  simp only [Pi.add_apply, Finset.sum_add_distrib, le_refl]

end Degrees

private theorem remainder_dualWeight {p : ℕ} {ι : Type} {dep : ι → ℕ} {β : Coordinate dep} {s : WittMultiIndex dep}
    (hs : (∀ β' ∈ s.support, β'.1.1 = β.1.1 ∧ β.1.2 < β'.1.2) ∧ dualIndexWeight p 1 s = 1 / (p : ℝ) ^ β.1.2)
    (ω : ι → ℝ) : dualIndexWeight p ω s = dualIndexWeight p ω (Finsupp.single β 1) := by
  have key : dualIndexWeight p ω s = ω β.1.1 * dualIndexWeight p 1 s := by
    rw [dualIndexWeight, dualIndexWeight, Finsupp.weight_apply, Finsupp.weight_apply, Finsupp.sum, Finsupp.sum,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun β' hβ' => ?_
    rw [(hs.1 β' hβ').1, Pi.one_apply, nsmul_eq_mul, nsmul_eq_mul]
    ring
  rw [key, hs.2, dualWeight_single]
  ring

namespace GradedWittAction
variable {p : ℕ} [Fact p.Prime] {ι : Type} [DecidableEq ι] {dep : ι → ℕ} (Z : GradedWittAction p dep)

private def SupportedOn (R : (Coordinate dep → ℕ) → (Coordinate dep → ℕ) → Prop) (f : Z.N.toSubmoduleModel.endomorphismAlgebra) : Prop :=
  ∀ t u, Z.G.π u * f * Z.G.π t ≠ 0 → R t u

private theorem sum_grid : ∑ u ∈ Z.G.π.support, Z.G.π u = 1 := Z.G.total

private theorem sum_blocks (f : Z.N.toSubmoduleModel.endomorphismAlgebra) :
    f = ∑ u ∈ Z.G.π.support, ∑ t ∈ Z.G.π.support, Z.G.π u * f * Z.G.π t := by
  calc f = (∑ u ∈ Z.G.π.support, Z.G.π u) * f * ∑ t ∈ Z.G.π.support, Z.G.π t := by
        rw [Z.sum_grid, one_mul, mul_one]
    _ = _ := by
      rw [Finset.sum_mul, Finset.sum_mul]
      exact Finset.sum_congr rfl fun u _ => Finset.mul_sum _ _ _

private theorem mul_block (f g : Z.N.toSubmoduleModel.endomorphismAlgebra) (t u : Coordinate dep → ℕ) :
    Z.G.π u * (f * g) * Z.G.π t =
      ∑ e ∈ Z.G.π.support, Z.G.π u * f * Z.G.π e * (Z.G.π e * g * Z.G.π t) := by
  rw [show f * g = f * (∑ e ∈ Z.G.π.support, Z.G.π e) * g by rw [Z.sum_grid, mul_one],
    Finset.mul_sum, Finset.sum_mul, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun e _ => ?_
  conv_lhs => rw [← Z.G.idem e]
  simp only [mul_assoc]

private theorem supported_zero (R : (Coordinate dep → ℕ) → (Coordinate dep → ℕ) → Prop) : Z.SupportedOn R 0 :=
  fun _ _ h => (h (by rw [mul_zero, zero_mul])).elim

private theorem supported_add {R : (Coordinate dep → ℕ) → (Coordinate dep → ℕ) → Prop} {f g : Z.N.toSubmoduleModel.endomorphismAlgebra}
    (hf : Z.SupportedOn R f) (hg : Z.SupportedOn R g) : Z.SupportedOn R (f + g) := fun t u h => by
  rw [mul_add, add_mul] at h
  by_cases hZeroBlock : Z.G.π u * f * Z.G.π t = 0
  · rw [hZeroBlock, zero_add] at h
    exact hg t u h
  · exact hf t u hZeroBlock

private theorem supported_sum {R : (Coordinate dep → ℕ) → (Coordinate dep → ℕ) → Prop} {κ : Type} (s : Finset κ)
    (f : κ → Z.N.toSubmoduleModel.endomorphismAlgebra) (h : ∀ k ∈ s, Z.SupportedOn R (f k)) : Z.SupportedOn R (∑ k ∈ s, f k) :=
  Finset.sum_induction f (Z.SupportedOn R) (fun _ _ => Z.supported_add) (Z.supported_zero R) h

private theorem supported_smul {R : (Coordinate dep → ℕ) → (Coordinate dep → ℕ) → Prop} {f : Z.N.toSubmoduleModel.endomorphismAlgebra}
    (c : PrimeFieldClosure p) (hf : Z.SupportedOn R f) : Z.SupportedOn R (c • f) := fun t u h =>
  hf t u fun h0 => h (by rw [mul_smul_comm, smul_mul_assoc, h0, smul_zero])

private theorem supported_mul {R R' R'' : (Coordinate dep → ℕ) → (Coordinate dep → ℕ) → Prop}
    {f g : Z.N.toSubmoduleModel.endomorphismAlgebra} (hf : Z.SupportedOn R f) (hg : Z.SupportedOn R' g)
    (h : ∀ t e u, R' t e → R e u → R'' t u) : Z.SupportedOn R'' (f * g) := fun t u hne => by
  rw [Z.mul_block] at hne
  obtain ⟨e, -, he⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
  exact h t e u (hg t e (right_ne_zero_of_mul he)) (hf e u (left_ne_zero_of_mul he))

private theorem supported_of_shift {R : (Coordinate dep → ℕ) → (Coordinate dep → ℕ) → Prop}
    {f : Z.N.toSubmoduleModel.endomorphismAlgebra} (s : Coordinate dep → ℕ) (hf : ∀ t, f * Z.G.π t = Z.G.π (t + s) * f)
    (hR : ∀ t, R t (t + s)) : Z.SupportedOn R f := fun t u hne => by
  by_cases hu : u = t + s
  · exact hu ▸ hR t
  · rw [mul_assoc, hf, ← mul_assoc, Z.G.orthogonal u _ hu, zero_mul] at hne
    exact (hne rfl).elim

private theorem supported_mono {R R' : (Coordinate dep → ℕ) → (Coordinate dep → ℕ) → Prop} {f : Z.N.toSubmoduleModel.endomorphismAlgebra}
    (hf : Z.SupportedOn R f) (h : ∀ t u, R t u → R' t u) : Z.SupportedOn R' f :=
  fun t u hne => h t u (hf t u hne)

section MonomialAction
variable [Fintype ι]

private theorem supported_one : Z.SupportedOn (MonomialShift p 0) 1 :=
  Z.supported_of_shift 0 (fun t => by rw [add_zero, one_mul, mul_one]) fun t => by
    simpa using monomialShift_self (p := p) t 0

private theorem supported_variable (β : Coordinate dep) :
    Z.SupportedOn (MonomialShift p (Finsupp.single β 1)) (Z.ϱ (MvPolynomial.X β)) := by
  rw [Z.generator]
  refine Z.supported_add (Z.supported_of_shift (Pi.single β 1) (Z.generator_step β) fun t => ?_)
    (Z.supported_sum _ _ fun s hs => Z.supported_of_shift s (Z.remainder_step β s) fun t => ?_)
  · rw [← Finsupp.single_eq_pi_single]
    exact monomialShift_self t _
  · have hl := Z.remainder_support β s hs
    have hne : s ≠ 0 := by
      rintro rfl
      have h0 := hl.2
      simp only [dualIndexWeight, map_zero] at h0
      exact one_div_ne_zero (pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero))
        h0.symm
    obtain ⟨β', hβ'⟩ := Finsupp.ne_iff.1 hne
    refine ⟨fun ω => ?_, ?_⟩
    · rw [(monomialShift_self (p := p) t s).1, remainder_dualWeight hl]
    · have h1 : 1 ≤ ∑ γ, s γ :=
        (Nat.one_le_iff_ne_zero.2 hβ').trans
          (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ β'))
      simp only [Finsupp.single_apply, Finset.sum_ite_eq, Finset.mem_univ, ite_true,
        Pi.add_apply, Finset.sum_add_distrib]
      omega

private theorem supported_power (β : Coordinate dep) (k : ℕ) :
    Z.SupportedOn (MonomialShift p (Finsupp.single β k)) (Z.ϱ (MvPolynomial.X β) ^ k) := by
  induction k with
  | zero =>
    rw [Finsupp.single_zero, pow_zero]
    exact Z.supported_one
  | succ k ih =>
    rw [pow_succ, Finsupp.single_add]
    exact Z.supported_mul ih (Z.supported_variable β) fun _ _ _ hb ha => monomialShift_add hb ha

private theorem supported_monomial (a : WittMultiIndex dep) :
    Z.SupportedOn (MonomialShift p a) (Z.ϱ (MvPolynomial.monomial a 1)) := by
  induction a using Finsupp.induction_linear with
  | zero =>
    rw [← MvPolynomial.C_apply, map_one, map_one]
    exact Z.supported_one
  | add a b ha hb =>
    rw [← mul_one (1 : PrimeFieldClosure p), ← MvPolynomial.monomial_mul_monomial, map_mul]
    exact Z.supported_mul ha hb fun _ _ _ hb' ha' => monomialShift_add hb' ha'
  | single β k =>
    rw [← MvPolynomial.X_pow_eq_monomial, map_pow]
    exact Z.supported_power β k

end MonomialAction

private theorem nilpotent_of_constant_zero [Finite ι] (ψ : CoordPolynomial (PrimeFieldClosure p) dep)
    (hψ : MvPolynomial.constantCoeff ψ = 0) : IsNilpotent (Z.ϱ ψ) := by
  have := Fintype.ofFinite ι
  have hRaises : Z.SupportedOn (fun t u => ∑ β, t β + 1 ≤ ∑ β, u β) (Z.ϱ ψ) := by
    rw [MvPolynomial.as_sum ψ, map_sum]
    refine Z.supported_sum _ _ fun a ha => ?_
    have ha0 : a ≠ 0 := by
      rintro rfl
      exact MvPolynomial.mem_support_iff.1 ha (by rwa [← MvPolynomial.constantCoeff_eq])
    obtain ⟨β, hβ⟩ := Finsupp.ne_iff.1 ha0
    have h1 : 1 ≤ ∑ γ, a γ :=
      (Nat.one_le_iff_ne_zero.2 hβ).trans
        (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ β))
    rw [show MvPolynomial.monomial a (ψ.coeff a) = ψ.coeff a • MvPolynomial.monomial a 1 by
      rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one], map_smul]
    exact Z.supported_smul _ (Z.supported_mono (Z.supported_monomial a) fun t u h => by have := h.2; omega)
  have hPowRaises : ∀ m : ℕ, Z.SupportedOn (fun t u => ∑ β, t β + m ≤ ∑ β, u β) (Z.ϱ ψ ^ m) := fun m => by
    induction m with
    | zero =>
      exact Z.supported_of_shift 0 (fun t => by rw [add_zero, pow_zero, one_mul, mul_one])
        fun t => by simp
    | succ m ih =>
      rw [pow_succ]
      exact Z.supported_mul ih hRaises fun _ _ _ h h' => by omega
  set top := Z.G.π.support.sup fun u => ∑ β, u β
  refine ⟨top + 1, ?_⟩
  rw [Z.sum_blocks (Z.ϱ ψ ^ (top + 1))]
  refine Finset.sum_eq_zero fun u hu => Finset.sum_eq_zero fun t _ => ?_
  by_contra hne
  have hle : ∑ β, u β ≤ top := Finset.le_sup (f := fun u => ∑ β, u β) hu
  have := hPowRaises (top + 1) t u hne
  omega

end GradedWittAction

theorem monomial_shift_and_units : ShiftAndUnits := by
  intro p _ ι _ _ dep Z
  refine ⟨fun a t u h ω => (Z.supported_monomial a t u h).1 ω, fun φ hφ => ?_⟩
  have hψ : MvPolynomial.constantCoeff (φ - 1) = 0 := by rw [map_sub, hφ, map_one, sub_self]
  have h := (Z.nilpotent_of_constant_zero (φ - 1) hψ).isUnit_one_add
  rwa [map_sub, map_one, add_sub_cancel] at h

end PrimeGeometry.Estimates

end RationalAbcReading.LocalGeometry
