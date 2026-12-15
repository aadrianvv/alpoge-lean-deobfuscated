import RationalAbc.LocalEstimate.TraceLength
import RationalAbc.LocalEstimate.WittLiftData

/-!
# Recovering vector coefficients from values

Readings of Alpöge–Anonymous–Claude, project 11.
Over an infinite field the Witt coordinates range over every tuple
of evaluation points. Testing by a linear functional recovers scalar
coefficients. Applying this to the quotient by the span of the values
puts every vector coefficient in that span.
-/

noncomputable section

namespace RationalAbcReading.LocalGeometry

open LinearSystems.Coordinates.GaussianGrid LinearSystems.Coordinates.WittCoordinates

open LinearSystems.Coordinates (LatticeExpression)

-- Project 11 · P.M44118 · lines 8–16
section
namespace LinearSystems.Coordinates.WittCoordinates
open MvPolynomial

variable {p : ℕ} [Fact p.Prime] {ι : Type} {dep : ι → ℕ} {K : Type} [CommRing K]
  {S S' : Type} [CommRing S] [Algebra K S] [CommRing S'] [Algebra K S']

omit [Fact p.Prime] in
theorem ev_X (z : CoordinateFamily p ι S) (v : Coordinate dep) : ev K dep z (X v) = (z v.1.1).coeff v.1.2 := aeval_X _ _
end LinearSystems.Coordinates.WittCoordinates
end

-- Project 11 · P.M14023 · lines 7–41, 92–137
section
namespace LinearSystems.Coordinates.GaussianGrid.VectorPolynomials
open MvPolynomial

variable {p : ℕ} [Fact p.Prime] {ι : Type} {dep : ι → ℕ} {K : Type} [Field K]
  {V V' : Type} [AddCommGroup V] [Module K V] [AddCommGroup V'] [Module K V']

abbrev monomialValue (ξ : WittCoordinates.CoordinateFamily p ι K) (I : WittCoordinates.WittMultiIndex dep) : K := WittCoordinates.ev K dep ξ (monomial I 1)

def evaluate (ξ : WittCoordinates.CoordinateFamily p ι K) : (WittCoordinates.WittMultiIndex dep →₀ V) →ₗ[K] V := Finsupp.lsum K fun I => monomialValue ξ I • LinearMap.id

omit [Fact p.Prime] in
theorem evaluate_eq_sum (ξ : WittCoordinates.CoordinateFamily p ι K) (x : WittCoordinates.WittMultiIndex dep →₀ V) : evaluate ξ x = x.sum fun I v => monomialValue ξ I • v := rfl

omit [Fact p.Prime] in
theorem evaluate_single (ξ : WittCoordinates.CoordinateFamily p ι K) (I : WittCoordinates.WittMultiIndex dep) (v : V) : evaluate ξ (Finsupp.single I v) = monomialValue ξ I • v := by
  rw [evaluate_eq_sum]
  exact Finsupp.sum_single_index (smul_zero _)

omit [Fact p.Prime] in
theorem evaluate_onFinset (ξ : WittCoordinates.CoordinateFamily p ι K) (s : Finset (WittCoordinates.WittMultiIndex dep)) (f : WittCoordinates.WittMultiIndex dep → V) (h : ∀ I, f I ≠ 0 → I ∈ s) :
    evaluate ξ (Finsupp.onFinset s f h) = ∑ I ∈ s, monomialValue ξ I • f I := by
  rw [evaluate_eq_sum, Finsupp.onFinset_sum _ fun _ => smul_zero _]

omit [Fact p.Prime] in
theorem map_evaluate (φ : V →ₗ[K] V') (ξ : WittCoordinates.CoordinateFamily p ι K) (x : WittCoordinates.WittMultiIndex dep →₀ V) :
    φ (evaluate ξ x) = evaluate ξ (Finsupp.mapRange φ (map_zero φ) x) := by
  rw [evaluate_eq_sum, evaluate_eq_sum, Finsupp.sum_mapRange_index fun _ => smul_zero _, map_finsuppSum]
  simp only [map_smul]

omit [Fact p.Prime] in
theorem map_evaluate_mem {N : Submodule K V} (φ : V' →ₗ[K] V) {x : WittCoordinates.WittMultiIndex dep →₀ V'} (h : ∀ I, φ (x I) ∈ N)
    (ξ : WittCoordinates.CoordinateFamily p ι K) : φ (evaluate ξ x) ∈ N := by
  rw [evaluate_eq_sum, map_finsuppSum]
  exact N.sum_mem fun I _ => by simpa only [map_smul] using N.smul_mem _ (h I)
variable [Infinite K]

omit [Fact p.Prime] in
private theorem eq_zero_of_forall_eval_zero {Q : WittCoordinates.CoordPolynomial K dep} (h : ∀ ξ : WittCoordinates.CoordinateFamily p ι K, WittCoordinates.ev K dep ξ Q = 0) : Q = 0 := by
  refine MvPolynomial.funext fun x => ?_
  let ξ : WittCoordinates.CoordinateFamily p ι K := fun l => WittVector.mk p fun j => if h : j < dep l then x ⟨(l, j), h⟩ else 0
  have hξ : WittCoordinates.ev K dep ξ = aeval x := by
    refine algHom_ext fun v => ?_
    rw [WittCoordinates.ev_X, aeval_X]
    simp only [ξ, WittVector.coeff_mk, v.2, dite_true]
    rfl
  have := h ξ
  rw [hξ] at this
  rw [map_zero]
  exact this

omit [Fact p.Prime] in
theorem map_coeff_eq_zero (φ : V →ₗ[K] V') {x : WittCoordinates.WittMultiIndex dep →₀ V} (h : ∀ ξ : WittCoordinates.CoordinateFamily p ι K, φ (evaluate ξ x) = 0)
    (I : WittCoordinates.WittMultiIndex dep) : φ (x I) = 0 := by
  classical
  rw [← Module.forall_dual_apply_eq_zero_iff K]
  intro ℓ
  have h0 : (∑ L ∈ x.support, monomial L (ℓ (φ (x L))) : WittCoordinates.CoordPolynomial K dep) = 0 := by
    refine eq_zero_of_forall_eval_zero (p := p) fun ξ => ?_
    rw [← map_zero ℓ, ← h ξ, evaluate_eq_sum, Finsupp.sum, map_sum, map_sum, map_sum]
    refine Finset.sum_congr rfl fun L _ => ?_
    rw [map_smul, map_smul, smul_eq_mul, mul_comm, ← smul_eq_mul, ← map_smul, smul_monomial, smul_eq_mul, mul_one]
  have h1 := congrArg (fun Q : WittCoordinates.CoordPolynomial K dep => Q.coeff I) h0
  simp only [coeff_sum, coeff_monomial, Finset.sum_ite_eq', AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] at h1
  split_ifs at h1 with hI
  · exact h1
  · rw [Finsupp.notMem_support_iff.1 hI, map_zero, map_zero]

omit [Fact p.Prime] in
theorem map_coeff_mem {N : Submodule K V} (φ : V' →ₗ[K] V) {x : WittCoordinates.WittMultiIndex dep →₀ V'}
    (h : ∀ ξ : WittCoordinates.CoordinateFamily p ι K, φ (evaluate ξ x) ∈ N) (I : WittCoordinates.WittMultiIndex dep) : φ (x I) ∈ N :=
  (Submodule.Quotient.mk_eq_zero N).1 <|
    map_coeff_eq_zero (N.mkQ ∘ₗ φ) (fun ξ => (Submodule.Quotient.mk_eq_zero N).2 (h ξ)) I

omit [Fact p.Prime] in
theorem ext_of_evaluate_eq {x y : WittCoordinates.WittMultiIndex dep →₀ V} (h : ∀ ξ : WittCoordinates.CoordinateFamily p ι K, evaluate ξ x = evaluate ξ y) : x = y := by
  refine sub_eq_zero.1 (Finsupp.ext fun I => ?_)
  exact map_coeff_eq_zero (p := p) (LinearMap.id (R := K)) (x := x - y)
    (fun ξ => by rw [map_sub, h, sub_self, map_zero]) I

end LinearSystems.Coordinates.GaussianGrid.VectorPolynomials
end

-- Project 11 · P.M31764 · lines 8–12, 65–66, 83–88
section
open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
namespace LinearSystems.Coordinates.GaussianGrid
open ValuedSpace SubmoduleModel
section Geometry
variable {B : Type} [Fintype B] [DecidableEq B] (p : ℕ) [Fact p.Prime]
abbrev slotDepth (j : B → ℕ) : B → ℕ := fun β => j β + 1

variable {p} {j : B → ℕ}
abbrev evaluateAction {A : Type} [Ring A] [Algebra (PrimeFieldClosure p) A] (T : WittCoordinates.WittMultiIndex (slotDepth j) →₀ A) (ε : WittCoordinates.CoordinateFamily p B (PrimeFieldClosure p)) : A :=
  WittCoordinates.operatorValue T ε
end Geometry
end LinearSystems.Coordinates.GaussianGrid
end

-- Project 11 · P.M33397 · lines 8–14, 20–26
section
open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
namespace LinearSystems.Coordinates.GaussianGrid
open ValuedSpace SubmoduleModel

variable {B : Type} [Fintype B] [DecidableEq B] {p : ℕ} [Fact p.Prime] {j : B → ℕ} {M : ValuedSpace.{0} (PrimeFieldClosure p)} {c : ℕ}
theorem zero_of_evaluations_zero {V : Type} [AddCommGroup V] [Module (PrimeFieldClosure p) V] (x : WittCoordinates.WittMultiIndex (slotDepth j) →₀ V)
    (h : ∀ ξ : WittCoordinates.CoordinateFamily p B (PrimeFieldClosure p), (x.sum fun I v => WittCoordinates.ev (PrimeFieldClosure p) (slotDepth j) ξ (MvPolynomial.monomial I 1) • v) = 0) :
    x = 0 := VectorPolynomials.ext_of_evaluate_eq (p := p) fun ξ => (h ξ).trans (map_zero _).symm
theorem coeff_mem_span_range {V : Type} [AddCommGroup V] [Module (PrimeFieldClosure p) V] (x : WittCoordinates.WittMultiIndex (slotDepth j) →₀ V) (J : WittCoordinates.WittMultiIndex (slotDepth j)) :
    x J ∈ Submodule.span (PrimeFieldClosure p) (Set.range fun ξ : WittCoordinates.CoordinateFamily p B (PrimeFieldClosure p) =>
      x.sum fun I v => WittCoordinates.ev (PrimeFieldClosure p) (slotDepth j) ξ (MvPolynomial.monomial I 1) • v) :=
  VectorPolynomials.map_coeff_mem (p := p) LinearMap.id (fun ξ => Submodule.subset_span (Set.mem_range_self ξ)) J
end LinearSystems.Coordinates.GaussianGrid
end

end RationalAbcReading.LocalGeometry
