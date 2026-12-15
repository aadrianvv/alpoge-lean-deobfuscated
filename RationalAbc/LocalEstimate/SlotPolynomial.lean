import Mathlib.Algebra.Order.Antidiag.Finsupp
import RationalAbc.LocalEstimate.GridActionModel

/-!
# From a one-slot expansion to a multihomogeneous action

Project 11, P.M13836. At slot β and digit i, the Witt weight is p^i.
Raise that variable to the power p^(j β − i) and each occurrence
contributes p^(j β) to the slot degree. Thus an ordinary term of degree
b − a contributes (b − a) p^(j β) at β and zero in every other slot.
Multiplying in a fixed order adds these degree vectors, even for
noncommuting operator coefficients.

The input from P.M61352:29–37 uses cut a for the projector of index
a at a fixed resolution. The source obtains these projectors from an
opposite pair. Here we expose the family as an argument and retain all
four coefficient and block laws. The final proof only uses up and poly.
-/

noncomputable section
open scoped BigOperators
namespace RationalAbcReading.LocalGeometry.LinearSystems.Coordinates.GaussianGrid

section
variable {K : Type} [Field K]
variable {p n : ℕ}
def slotMonomial (ξ : WittVector p K) (I : Fin n →₀ ℕ) : K := ∏ j : Fin n, (ξ.coeff j ^ p ^ (n - 1 - j)) ^ I j

structure SlotPolynomial (M : ValuedSpace.{0} K) (cut : ℤ → M.toSubmoduleModel.endomorphismAlgebra) (f : WittVector p K → M.toSubmoduleModel.endomorphismAlgebra) (co : (Fin n →₀ ℕ) → M.toSubmoduleModel.endomorphismAlgebra) : Prop where
  zero : co 0 = 1
  deg : ∀ I a, cut a * co I = co I * cut (a + I.degree)
  up : ∀ ξ a b, b < a → cut a * f ξ * cut b = 0
  poly : ∀ ξ a (k : ℕ), cut a * f ξ * cut (a + k) =
    ∑ I ∈ Finset.finsuppAntidiag Finset.univ k, slotMonomial ξ I • (co I * cut (a + k))
end

variable {B : Type} [DecidableEq B] {p : ℕ} [Fact p.Prime] {j : B → ℕ}

section Algebra
variable {A : Type} [Ring A] [Algebra (PrimeFieldClosure p) A]

-- Every term in the support has the prescribed multidegree.
variable (p j A) in
def homogeneousActions (w : B → ℤ) : AddSubmonoid (WittCoordinates.CoordinateFamily p B (PrimeFieldClosure p) → A) where
  carrier := {F | ∃ co : WittCoordinates.WittMultiIndex (slotDepth j) →₀ A, (∀ I ∈ co.support, ∀ β, (WittCoordinates.slotDegree p I β : ℤ) = w β) ∧ ∀ ξ, F ξ = evaluateAction co ξ}
  zero_mem' := ⟨0, by simp, fun ξ => by simp [WittCoordinates.operatorValue]⟩
  add_mem' := by
    classical
    rintro F F' ⟨co, hw, hF⟩ ⟨co', hw', hF'⟩
    refine ⟨co + co', fun I hI => (Finset.mem_union.1 (Finsupp.support_add hI)).elim (hw I) (hw' I), fun ξ => ?_⟩
    rw [Pi.add_apply, hF, hF']
    exact (Finsupp.sum_add_index' (fun _ => smul_zero _) fun _ _ _ => smul_add _ _ _).symm

theorem monomial_mem_homogeneousActions {w : B → ℤ} {I : WittCoordinates.WittMultiIndex (slotDepth j)} (hI : ∀ β, (WittCoordinates.slotDegree p I β : ℤ) = w β) (a : A) :
    (fun ξ => WittCoordinates.ev (PrimeFieldClosure p) (slotDepth j) ξ (MvPolynomial.monomial I 1) • a) ∈ homogeneousActions p j A w := by
  refine ⟨Finsupp.single I a, fun J hJ => ?_, fun ξ => ?_⟩
  · rwa [Finset.mem_singleton.1 (Finsupp.support_single_subset hJ)]
  · rw [evaluateAction, WittCoordinates.operatorValue, Finsupp.sum_single_index (by exact smul_zero _)]

theorem one_mem_homogeneousActions : 1 ∈ homogeneousActions p j A 0 := by
  have := monomial_mem_homogeneousActions (p := p) (j := j) (w := 0) (I := 0) (fun β => by simp [WittCoordinates.slotDegree]) (1 : A)
  simpa [Pi.one_def] using this

-- Expand the product in order. Only the scalar factors move past operators.
theorem mul_mem_homogeneousActions {w w' : B → ℤ} {F F' : WittCoordinates.CoordinateFamily p B (PrimeFieldClosure p) → A} (h : F ∈ homogeneousActions p j A w) (h' : F' ∈ homogeneousActions p j A w') :
    F * F' ∈ homogeneousActions p j A (w + w') := by
  obtain ⟨co, hw, hF⟩ := h
  obtain ⟨co', hw', hF'⟩ := h'
  have expand : F * F' = ∑ I ∈ co.support, ∑ J ∈ co'.support,
      fun ξ => WittCoordinates.ev (PrimeFieldClosure p) (slotDepth j) ξ (MvPolynomial.monomial (I + J) 1) • (co I * co' J) := by
    ext ξ
    simp only [Pi.mul_apply, hF, hF', WittCoordinates.operatorValue, Finsupp.sum, Finset.sum_mul_sum, Finset.sum_apply, smul_mul_smul_comm,
      ← map_mul, MvPolynomial.monomial_mul_monomial, mul_one]
  rw [expand]
  refine sum_mem fun I hI => sum_mem fun J hJ => monomial_mem_homogeneousActions (fun β => ?_) _
  rw [Pi.add_apply, ← hw I hI, ← hw' J hJ, WittCoordinates.slotDegree, map_add, Nat.cast_add]
  rfl

theorem prod_mem_homogeneousActions {w : B → B → ℤ} {F : B → WittCoordinates.CoordinateFamily p B (PrimeFieldClosure p) → A} (h : ∀ β, F β ∈ homogeneousActions p j A (w β))
    (l : List B) : (fun ξ => (l.map fun β => F β ξ).prod) ∈ homogeneousActions p j A (l.map w).sum := by
  induction l with
  | nil => exact one_mem_homogeneousActions
  | cons β l ih => exact mul_mem_homogeneousActions (h β) ih
end Algebra

def slotCoordinate (β : B) (i : Fin (j β + 1)) : WittCoordinates.Coordinate (slotDepth j) := ⟨(β, i), i.2⟩

-- Embed the exponent vector from the single slot using the digit-dependent power.
variable (p) in
def liftSlotIndex (β : B) (I : Fin (j β + 1) →₀ ℕ) : WittCoordinates.WittMultiIndex (slotDepth j) :=
  ∑ i, Finsupp.single (slotCoordinate β i) (p ^ (j β - i) * I i)

omit [DecidableEq B] in
theorem ev_liftSlotIndex (ξ : WittCoordinates.CoordinateFamily p B (PrimeFieldClosure p)) (β : B) (I : Fin (j β + 1) →₀ ℕ) :
    WittCoordinates.ev (PrimeFieldClosure p) (slotDepth j) ξ (MvPolynomial.monomial (liftSlotIndex p β I) 1) = slotMonomial (ξ β) I := by
  rw [liftSlotIndex, MvPolynomial.monomial_sum_one, map_prod, slotMonomial]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [← MvPolynomial.X_pow_eq_monomial, map_pow, WittCoordinates.ev, MvPolynomial.aeval_X, pow_mul]
  rfl

omit [Fact p.Prime] in
theorem slotDegree_liftSlotIndex (β β' : B) (I : Fin (j β + 1) →₀ ℕ) :
    WittCoordinates.slotDegree p (liftSlotIndex p β I) β' = if β = β' then (∑ i, I i) * p ^ j β else 0 := by
  have term : ∀ (i : Fin (j β + 1)) (m : ℕ),
      WittCoordinates.slotDegree p (Finsupp.single (slotCoordinate β i) m) β' = m * if β = β' then p ^ (i : ℕ) else 0 :=
    fun i m => Finsupp.weight_single _ _ _
  rw [WittCoordinates.slotDegree, liftSlotIndex, map_sum]
  simp only [← WittCoordinates.slotDegree.eq_1, term]
  split_ifs
  · rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_right_comm, ← pow_add, Nat.sub_add_cancel (Nat.le_of_lt_succ i.2), mul_comm]
  · simp

-- Blocks with b < a vanish. Otherwise apply the lift to each summand
-- on the finite antidiagonal of total degree b − a.
theorem homogeneous_of_slot {M : ValuedSpace.{0} (PrimeFieldClosure p)} {β : B} {cut : ℤ → M.toSubmoduleModel.endomorphismAlgebra}
    {f : WittVector p (PrimeFieldClosure p) → M.toSubmoduleModel.endomorphismAlgebra} {co : (Fin (j β + 1) →₀ ℕ) → M.toSubmoduleModel.endomorphismAlgebra} (h : SlotPolynomial M cut f co) (a b : ℤ) :
    (fun ξ => cut a * f (ξ β) * cut b) ∈ homogeneousActions p j (M.toSubmoduleModel.endomorphismAlgebra) (Pi.single β ((b - a) * p ^ j β)) := by
  rcases lt_or_ge b a with hab | hab
  · simp only [h.up _ a b hab]
    exact zero_mem _
  obtain ⟨k, rfl⟩ := Int.le.dest hab
  simp only [h.poly, ← ev_liftSlotIndex]
  rw [← Finset.sum_fn]
  refine sum_mem fun I hI => monomial_mem_homogeneousActions (fun β' => ?_) _
  rw [slotDegree_liftSlotIndex, (Finset.mem_finsuppAntidiag.1 hI).1]
  by_cases e : β = β'
  · subst e
    simp
  · simp [e]

end RationalAbcReading.LocalGeometry.LinearSystems.Coordinates.GaussianGrid
