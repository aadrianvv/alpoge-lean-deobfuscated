import RationalAbc.LocalEstimate.GridActionModel
import RationalAbc.Auxiliary.Calculus
import RationalAbc.Certificates.Derivative

/-!
# Translating vector coefficients and controlling their degrees

Project 11, readings of Alpöge–Anonymous–Claude. If mₐ denotes a Witt
monomial, shifting Q with vector v gives a two-variable polynomial whose
value at ξ and ε is mₐ(ξ) Q(ξ + ε) • v. For Q = mᵦ a nonzero coefficient
at (I, J) has slot degrees adding up to those of (a, b).

For a grid action U, apply this identity to the coefficients of its
inverse and of U. Summing gives the monomial at ξ + ε times the operator
U(ξ)⁻¹ U(ξ + ε). The degree identity controls each block. Combining it
with the defect bound kills every coefficient whose output degree in
some slot β exceeds the input degree by more than c · p^(j β).
-/

noncomputable section

namespace RationalAbcReading.LocalGeometry

-- P.M44118:55, 78, 137–138, 176–177. Apply the scalar calculus at the local model.
namespace LinearSystems.Coordinates.WittCoordinates
open MvPolynomial

variable {p : ℕ} [Fact p.Prime] {ι : Type} {dep : ι → ℕ} {K : Type} [CommRing K]
  {S S' : Type} [CommRing S] [Algebra K S] [CommRing S'] [Algebra K S']

theorem ev_zero (Q : CoordPolynomial K dep) : ev K dep (0 : CoordinateFamily p ι K) Q = constantCoeff Q := by
  exact RationalAbcReading.Elimination.eval_zero_family_constantCoeff (p := p) (S := K) Q

theorem D_eq_coeff (I : WittMultiIndex dep) (Q : CoordPolynomial K dep) : D p K I Q = (wittAdditionPullback p dep K Q).coeff I := rfl

theorem ev_add (x η : CoordinateFamily p ι S) (Q : CoordPolynomial K dep) {s : Finset (WittMultiIndex dep)} (hs : (wittAdditionPullback p dep K Q).support ⊆ s) :
    ev K dep (x + η) Q = ∑ I ∈ s, ev K dep x (D p K I Q) * ev K dep η (monomial I 1) := by
  exact RationalAbcReading.Auxiliary.evalWitt_add (p := p) (dep := dep) (K := K) x η Q hs

theorem support_D [DecidableEq ι] {I a : WittMultiIndex dep} {Q : CoordPolynomial K dep} (ha : a ∈ (D p K I Q).support) :
    ∃ b ∈ Q.support, slotDegree p b = slotDegree p a + slotDegree p I := by
  exact RationalAbcReading.Certificates.support_derivative (p := p) (K := K) (dep := dep) (Q := Q) ha

end LinearSystems.Coordinates.WittCoordinates

-- P.M14023:43–90. TraceEvaluation supplies the other two portions.
section
namespace LinearSystems.Coordinates.GaussianGrid.VectorPolynomials
open MvPolynomial

variable {p : ℕ} [Fact p.Prime] {ι : Type} {dep : ι → ℕ} {K : Type} [Field K]
  {V V' : Type} [AddCommGroup V] [Module K V] [AddCommGroup V'] [Module K V']

theorem evaluate_zero (x : WittCoordinates.WittMultiIndex dep →₀ V) : evaluate (0 : WittCoordinates.CoordinateFamily p ι K) x = x 0 := by
  classical
  rw [evaluate_eq_sum, Finsupp.sum_eq_single 0]
  · rw [monomialValue, WittCoordinates.ev_zero, constantCoeff_monomial, ite_eq_left rfl, one_smul]
  · intro I _ hI
    rw [monomialValue, WittCoordinates.ev_zero, constantCoeff_monomial, ite_eq_right hI, zero_smul]
  · intro _
    exact smul_zero _

def scaleVector (Q : WittCoordinates.CoordPolynomial K dep) (v : V) : WittCoordinates.WittMultiIndex dep →₀ V :=
  Finsupp.onFinset Q.support (fun I => Q.coeff I • v) fun _ h => mem_support_iff.2 (left_ne_zero_of_smul h)

theorem scaleVector_apply (Q : WittCoordinates.CoordPolynomial K dep) (v : V) (I : WittCoordinates.WittMultiIndex dep) : scaleVector Q v I = Q.coeff I • v := rfl

omit [Fact p.Prime] in
theorem evaluate_scaleVector (ξ : WittCoordinates.CoordinateFamily p ι K) (Q : WittCoordinates.CoordPolynomial K dep) (v : V) : evaluate ξ (scaleVector Q v) = WittCoordinates.ev K dep ξ Q • v := by
  rw [scaleVector, evaluate_onFinset]
  conv_rhs => rw [Q.as_sum, map_sum, Finset.sum_smul]
  refine Finset.sum_congr rfl fun I _ => ?_
  rw [smul_smul, mul_comm, ← smul_eq_mul (Q.coeff I), ← map_smul, smul_monomial, smul_eq_mul, mul_one]

def shift (p : ℕ) [Fact p.Prime] (a : WittCoordinates.WittMultiIndex dep) (Q : WittCoordinates.CoordPolynomial K dep) (v : V) : WittCoordinates.WittMultiIndex dep →₀ WittCoordinates.WittMultiIndex dep →₀ V :=
  Finsupp.onFinset (WittCoordinates.wittAdditionPullback p dep K Q).support (fun J => scaleVector (monomial a 1 * WittCoordinates.D p K J Q) v) fun J h =>
    mem_support_iff.2 fun h0 => h (by ext I; simp [scaleVector_apply, WittCoordinates.D_eq_coeff, h0])

theorem shift_apply (a J I : WittCoordinates.WittMultiIndex dep) (Q : WittCoordinates.CoordPolynomial K dep) (v : V) :
    shift p a Q v J I = (monomial a 1 * WittCoordinates.D p K J Q).coeff I • v := rfl

theorem evaluate_shift (ξ ε : WittCoordinates.CoordinateFamily p ι K) (a : WittCoordinates.WittMultiIndex dep) (Q : WittCoordinates.CoordPolynomial K dep) (v : V) :
    evaluate ξ (evaluate ε (shift p a Q v)) = (monomialValue ξ a * WittCoordinates.ev K dep (ξ + ε) Q) • v := by
  rw [shift, evaluate_onFinset, map_sum, WittCoordinates.ev_add ξ ε Q subset_rfl, Finset.mul_sum, Finset.sum_smul]
  refine Finset.sum_congr rfl fun J _ => ?_
  rw [map_smul, evaluate_scaleVector, smul_smul, map_mul]
  congr 1
  ring

omit [Fact p.Prime] in
theorem slotDegree_add [DecidableEq ι] (a b : WittCoordinates.WittMultiIndex dep) : WittCoordinates.slotDegree p (a + b) = WittCoordinates.slotDegree p a + WittCoordinates.slotDegree p b :=
  funext fun _ => map_add _ _ _

theorem shift_degree [DecidableEq ι] {a b J I : WittCoordinates.WittMultiIndex dep} {v : V} (h : shift p a (monomial b (1 : K)) v J I ≠ 0) :
    WittCoordinates.slotDegree p a + WittCoordinates.slotDegree p b = WittCoordinates.slotDegree p I + WittCoordinates.slotDegree p J := by
  have h1 : I ∈ (monomial a (1 : K) * WittCoordinates.D p K J (monomial b 1)).support :=
    mem_support_iff.2 (left_ne_zero_of_smul h)
  obtain ⟨a', ha', I', hI', rfl⟩ := Finset.mem_add.1 (support_mul _ _ h1)
  obtain ⟨b', hb', e⟩ := WittCoordinates.support_D hI'
  rw [Finset.mem_singleton.1 (support_monomial_subset ha'), slotDegree_add, add_assoc, ← e,
    Finset.mem_singleton.1 (support_monomial_subset hb')]

end LinearSystems.Coordinates.GaussianGrid.VectorPolynomials
end

-- P.M13501. Keep the additive instances coherent in the nested Finsupps.
section
attribute [local instance 2000] AddCommGroup.toAddCommMonoid AddCommMonoid.toAddMonoid AddMonoid.toAddZeroClass AddZeroClass.toZero
namespace LinearSystems.Coordinates.GaussianGrid.VectorPolynomials
open ValuedSpace SubmoduleModel MvPolynomial

section Blocks
variable {K : Type} [Field K] {M : ValuedSpace.{0} K} {ι : Type} (G : GridProjections M ι)

theorem sum_blocks (t : M.toSubmoduleModel.endomorphismAlgebra) : t = ∑ h' ∈ G.π.support, ∑ h ∈ G.π.support, G.π h' * t * G.π h := by
  have h1 : ∑ h ∈ G.π.support, G.π h = 1 := G.total
  simp only [← Finset.mul_sum, ← Finset.sum_mul, h1, mul_one, one_mul]

theorem eq_zero_of_blocks {t : M.toSubmoduleModel.endomorphismAlgebra} (h : ∀ h' h, G.π h' * t * G.π h = 0) : t = 0 := by
  rw [sum_blocks G t]
  simp only [h, Finset.sum_const_zero]

theorem exists_intermediate_block {a b : M.toSubmoduleModel.endomorphismAlgebra} {h' h : ι} (hBlock : G.π h' * (a * b) * G.π h ≠ 0) :
    ∃ k, G.π h' * a * G.π k ≠ 0 ∧ G.π k * b * G.π h ≠ 0 := by
  have h1 : ∑ k ∈ G.π.support, G.π k = 1 := G.total
  have e : G.π h' * (a * b) * G.π h = ∑ k ∈ G.π.support, (G.π h' * a * G.π k) * (G.π k * b * G.π h) := by
    have : ∀ k, (G.π h' * a * G.π k) * (G.π k * b * G.π h) = G.π h' * a * (G.π k * G.π k) * (b * G.π h) :=
      fun k => by simp only [mul_assoc]
    simp only [this, G.idem, ← Finset.sum_mul, ← Finset.mul_sum, h1, mul_one]
    simp only [mul_assoc]
  rw [e] at hBlock
  obtain ⟨k, -, hk⟩ := Finset.exists_ne_zero_of_sum_ne_zero hBlock
  exact ⟨k, left_ne_zero_of_mul hk, right_ne_zero_of_mul hk⟩

theorem commute_grid_projection {t : M.toSubmoduleModel.endomorphismAlgebra} {S S' : Set ι} (hS : ∀ h' h, G.π h' * t * G.π h ≠ 0 → (h ∈ S ↔ h' ∈ S')) :
    t * G.projectGrid S = G.projectGrid S' * t := by
  classical
  have h1 : ∑ k ∈ G.π.support, G.π k = 1 := G.total
  have e₁ : t * G.projectGrid S = ∑ h' ∈ G.π.support, ∑ h ∈ G.π.support, if h ∈ S then G.π h' * t * G.π h else 0 := by
    rw [← one_mul (t * _), ← h1, Finset.sum_mul]
    refine Finset.sum_congr rfl fun h' _ => ?_
    simp only [GridProjections.projectGrid, Finsupp.sum, Finset.mul_sum, mul_ite, mul_zero, mul_assoc]
  have e₂ : G.projectGrid S' * t = ∑ h' ∈ G.π.support, ∑ h ∈ G.π.support, if h' ∈ S' then G.π h' * t * G.π h else 0 := by
    rw [← mul_one (_ * t), ← h1, Finset.mul_sum, Finset.sum_comm]
    refine Finset.sum_congr rfl fun h _ => ?_
    simp only [GridProjections.projectGrid, Finsupp.sum, Finset.sum_mul, ite_mul, zero_mul]
  rw [e₁, e₂]
  refine Finset.sum_congr rfl fun h' _ => Finset.sum_congr rfl fun h _ => ?_
  by_cases h0 : G.π h' * t * G.π h = 0
  · simp only [h0, ite_self]
  · simp only [hS h' h h0]
end Blocks

variable {B : Type} [DecidableEq B] {p : ℕ} [Fact p.Prime] {j : B → ℕ} {M : ValuedSpace.{0} (PrimeFieldClosure p)} {c : ℕ}
  (w : CellGrid M j c)

abbrev multiplyBoth (l r : M.toSubmoduleModel.endomorphismAlgebra) : M.toSubmoduleModel.endomorphismAlgebra →ₗ[PrimeFieldClosure p] M.toSubmoduleModel.endomorphismAlgebra :=
  LinearMap.mulRight (PrimeFieldClosure p) r ∘ₗ LinearMap.mulLeft (PrimeFieldClosure p) l

theorem multiplyBoth_apply (l r a : M.toSubmoduleModel.endomorphismAlgebra) : multiplyBoth l r a = l * a * r := rfl

theorem inverse_block_le {ε : WittCoordinates.CoordinateFamily p B (PrimeFieldClosure p)} {h h' : B → ℕ} (hBlock : w.G.π h' * (w.U ε)⁻¹.1 * w.G.π h ≠ 0) (β : B) :
    h β ≤ h' β := by
  by_contra hlt
  rw [w.inv_eq] at hBlock
  refine hBlock (map_evaluate_mem (N := ⊥) (multiplyBoth (w.G.π h') (w.G.π h)) (x := w.invCoeffs) (fun a => ?_) ε)
  by_contra ha
  have e := w.hom a h h' (Or.inr ha) β
  have := Nat.mul_lt_mul_of_pos_right (not_le.1 hlt) (pow_pos (Fact.out : p.Prime).pos (j β))
  omega

def translatedAction (I : WittCoordinates.WittMultiIndex (slotDepth j)) : WittCoordinates.WittMultiIndex (slotDepth j) →₀ WittCoordinates.WittMultiIndex (slotDepth j) →₀ M.toSubmoduleModel.endomorphismAlgebra :=
  ∑ a ∈ w.invCoeffs.support, ∑ b ∈ w.co.support, shift p a (monomial (b + I) (1 : PrimeFieldClosure p)) (w.invCoeffs a * w.co b)

theorem evaluate_translatedAction (I : WittCoordinates.WittMultiIndex (slotDepth j)) (ξ ε : WittCoordinates.CoordinateFamily p B (PrimeFieldClosure p)) :
    evaluate ξ (evaluate ε (translatedAction w I)) = monomialValue (ξ + ε) I • ((w.U ξ)⁻¹ * w.U (ξ + ε)).1 := by
  rw [Units.val_mul, w.inv_eq, w.U_eq]
  simp only [translatedAction, map_sum, evaluate_shift, evaluateAction, WittCoordinates.operatorValue, Finsupp.sum, Finset.sum_mul_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  have e : (monomial (b + I) 1 : WittCoordinates.CoordPolynomial (PrimeFieldClosure p) (slotDepth j)) = monomial b 1 * monomial I 1 := by
    rw [monomial_mul_monomial, one_mul]
  rw [smul_mul_smul_comm, smul_smul, e, map_mul]
  congr 1
  ring

theorem translatedAction_degree {I J I' : WittCoordinates.WittMultiIndex (slotDepth j)} {h h' : B → ℕ} (hBlock : w.G.π h' * translatedAction w I J I' * w.G.π h ≠ 0) (β : B) :
    h' β * p ^ j β + WittCoordinates.slotDegree p I β = h β * p ^ j β + WittCoordinates.slotDegree p I' β + WittCoordinates.slotDegree p J β := by
  simp only [translatedAction, Finsupp.coe_finsetSum, Finset.sum_apply, Finset.mul_sum, Finset.sum_mul] at hBlock
  obtain ⟨a, -, hBlock⟩ := Finset.exists_ne_zero_of_sum_ne_zero hBlock
  obtain ⟨b, -, hBlock⟩ := Finset.exists_ne_zero_of_sum_ne_zero hBlock
  have e := congrFun (shift_degree fun h0 => hBlock (by rw [h0, mul_zero, zero_mul])) β
  have hab : w.G.π h' * (w.invCoeffs a * w.co b) * w.G.π h ≠ 0 := fun h0 => hBlock (by
    rw [shift_apply, mul_smul_comm, smul_mul_assoc, h0, smul_zero])
  obtain ⟨k, hk', hk⟩ := exists_intermediate_block w.G hab
  have e₁ := w.hom a k h' (Or.inr hk') β
  have e₂ := w.hom b h k (Or.inl hk) β
  simp only [slotDegree_add, Pi.add_apply] at e
  omega

theorem translatedAction_eq_zero {I I' : WittCoordinates.WittMultiIndex (slotDepth j)} {β : B} (hI : WittCoordinates.slotDegree p I β + c * p ^ j β < WittCoordinates.slotDegree p I' β)
    (J : WittCoordinates.WittMultiIndex (slotDepth j)) : translatedAction w I J I' = 0 := by
  refine map_coeff_eq_zero (p := p) (Finsupp.lapply (R := PrimeFieldClosure p) I') (fun ε => ?_) J
  suffices hz : (w.U ε)⁻¹.1 * evaluate ε (translatedAction w I) I' = 0 from (Units.mul_right_eq_zero _).1 hz
  refine eq_zero_of_blocks w.G fun h' h => ?_
  rw [← mul_assoc]
  by_cases hc : h β + c < h' β
  ·
    refine map_coeff_eq_zero (p := p) (multiplyBoth (w.G.π h' * (w.U ε)⁻¹.1) (w.G.π h)) (fun ξ => ?_) I'
    have e := w.defect_bound ξ ε h h' β hc
    rw [evaluate_translatedAction, map_smul]
    refine smul_eq_zero_of_right _ ?_
    simpa only [multiplyBoth_apply, Units.val_mul, mul_assoc] using e
  ·
    refine map_evaluate_mem (N := ⊥) (multiplyBoth (w.G.π h' * (w.U ε)⁻¹.1) (w.G.π h) ∘ₗ Finsupp.lapply I') (fun J => ?_) ε
    by_contra hBlock
    have hne' : w.G.π h' * ((w.U ε)⁻¹.1 * translatedAction w I J I') * w.G.π h ≠ 0 := by rwa [← mul_assoc]
    obtain ⟨k, hk', hk⟩ := exists_intermediate_block w.G hne'
    have e := translatedAction_degree w hk β
    have hle := Nat.mul_le_mul_right (p ^ j β) ((inverse_block_le w hk' β).trans (not_lt.1 hc))
    rw [add_mul] at hle
    omega

end LinearSystems.Coordinates.GaussianGrid.VectorPolynomials
end

end RationalAbcReading.LocalGeometry
