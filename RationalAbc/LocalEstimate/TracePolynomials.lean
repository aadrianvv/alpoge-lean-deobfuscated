import RationalAbc.LocalEstimate.TraceEvaluation

/-!
# Assembling a polynomial action from its blocks

Project 11, P.M79861. Reading of Alpöge–Anonymous–Claude.
TraceModel already gives the quotient action on operators preserving
both endpoints, with zero as the default off that subalgebra.
Here the action on coefficients commutes with evaluation when each
coefficient preserves the endpoints. A blockwise polynomial identity
holds coefficient by coefficient. Summing over the finite support of
the grid recovers a single polynomial with the block restrictions intact.
-/

noncomputable section

namespace RationalAbcReading.LocalGeometry

open scoped BigOperators
namespace LinearSystems.Coordinates.GaussianGrid.InducedOperators
open ValuedSpace SubmoduleModel

section Descent
variable {K : Type} [Field K] {M : ValuedSpace.{0} K} {b a : M.Sub Unit} (h : b ≤ a)
variable {h} {f g : M.toSubmoduleModel.endomorphismAlgebra}
theorem inducedOperator_smul (r : K) (hf : f ∈ stabilizerPair b a) : inducedOperator h (r • f) = r • inducedOperator h f := by
  rw [inducedOperator_eq hf, inducedOperator_eq (Subalgebra.smul_mem _ hf r), ← map_smul]
  rfl

theorem inducedOperator_sum {ι : Type} (s : Finset ι) {F : ι → M.toSubmoduleModel.endomorphismAlgebra} (hF : ∀ i ∈ s, F i ∈ stabilizerPair b a) :
    inducedOperator h (∑ i ∈ s, F i) = ∑ i ∈ s, inducedOperator h (F i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using inducedOperator_zero
  | insert i s hi ih =>
    have hs : ∀ k ∈ s, F k ∈ stabilizerPair b a := fun k hk => hF k (Finset.mem_insert_of_mem hk)
    rw [Finset.sum_insert hi, Finset.sum_insert hi, inducedOperator_add (hF i (Finset.mem_insert_self i s)) (sum_mem hs), ih hs]

def inducedUnit (u : M.toSubmoduleModel.endomorphismAlgebraˣ) (hu : u.1 ∈ stabilizerPair b a) (hu' : u⁻¹.1 ∈ stabilizerPair b a) :
    (M.subquotient b a h).toSubmoduleModel.endomorphismAlgebraˣ :=
  Units.mk (inducedOperator h u.1) (inducedOperator h u⁻¹.1) (by rw [← inducedOperator_mul hu hu', Units.mul_inv, inducedOperator_one])
    (by rw [← inducedOperator_mul hu' hu, Units.inv_mul, inducedOperator_one])

variable (h)
theorem length_trace_unit (S : M.Sub Unit) : subspaceLength (traceTo h Unit S) = subspaceLength (S ⊓ a) - subspaceLength (S ⊓ b) := by
  rw [length_traceTo, Sub.pow_unit, Sub.pow_unit]
end Descent

section Poly
variable {B : Type} [Fintype B] [DecidableEq B] {p : ℕ} [Fact p.Prime] {j : B → ℕ}

theorem coeff_mem_of_values_mem {A : Type} [Ring A] [Algebra (PrimeFieldClosure p) A] (T : WittCoordinates.WittMultiIndex (slotDepth j) →₀ A) (V : Submodule (PrimeFieldClosure p) A)
    (h : ∀ ξ : WittCoordinates.CoordinateFamily p B (PrimeFieldClosure p), evaluateAction T ξ ∈ V) (I : WittCoordinates.WittMultiIndex (slotDepth j)) : T I ∈ V :=
  (Submodule.span_le.2 (Set.range_subset_iff.2 h)) (coeff_mem_span_range T I)

omit [Fintype B] [DecidableEq B] in
theorem evaluateAction_sum {A ι : Type} [Ring A] [Algebra (PrimeFieldClosure p) A] (s : Finset ι) (T : ι → WittCoordinates.WittMultiIndex (slotDepth j) →₀ A)
    (ξ : WittCoordinates.CoordinateFamily p B (PrimeFieldClosure p)) : evaluateAction (∑ i ∈ s, T i) ξ = ∑ i ∈ s, evaluateAction (T i) ξ :=
  (Finsupp.sum_finsetSum_index (fun _ => smul_zero _) fun _ _ _ => smul_add _ _ _).symm

omit [Fintype B] [DecidableEq B] in
theorem evaluateAction_induced {M : ValuedSpace.{0} (PrimeFieldClosure p)} {b a : M.Sub Unit} (h : b ≤ a) (T : WittCoordinates.WittMultiIndex (slotDepth j) →₀ M.toSubmoduleModel.endomorphismAlgebra)
    (hT : ∀ I, T I ∈ stabilizerPair b a) (ξ : WittCoordinates.CoordinateFamily p B (PrimeFieldClosure p)) :
    evaluateAction (T.mapRange (inducedOperator h) inducedOperator_zero) ξ = inducedOperator h (evaluateAction T ξ) := by
  rw [evaluateAction, WittCoordinates.operatorValue, Finsupp.sum_mapRange_index fun _ => smul_zero _, evaluateAction, WittCoordinates.operatorValue, Finsupp.sum, Finsupp.sum,
    inducedOperator_sum _ fun I _ => Subalgebra.smul_mem _ (hT I) _]
  exact Finset.sum_congr rfl fun I _ => (inducedOperator_smul _ (hT I)).symm

theorem coeff_of_block {A : Type} [Ring A] [Algebra (PrimeFieldClosure p) A] {T T' : WittCoordinates.WittMultiIndex (slotDepth j) →₀ A} {x y : A}
    (h : ∀ ξ : WittCoordinates.CoordinateFamily p B (PrimeFieldClosure p), x * evaluateAction T ξ * y = evaluateAction T' ξ) (I : WittCoordinates.WittMultiIndex (slotDepth j)) : x * T I * y = T' I := by
  have h0 : x * 0 * y = 0 := by rw [mul_zero, zero_mul]
  have zero : T.mapRange (fun t => x * t * y) h0 - T' = 0 := zero_of_evaluations_zero (p := p) _ fun ξ => by
    rw [Finsupp.sum_sub_index fun _ _ _ => smul_sub _ _ _, Finsupp.sum_mapRange_index fun _ => smul_zero _,
      sub_eq_zero]
    refine Eq.trans ?_ (h ξ)
    rw [evaluateAction, WittCoordinates.operatorValue, Finsupp.sum, Finsupp.sum, Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun J _ => by rw [mul_smul_comm, smul_mul_assoc]
  simpa only [Finsupp.mapRange_apply] using DFunLike.congr_fun (sub_eq_zero.1 zero) I

theorem assemble_blocks {M : ValuedSpace.{0} (PrimeFieldClosure p)} {ι : Type} (G : GridProjections M ι) (F : WittCoordinates.CoordinateFamily p B (PrimeFieldClosure p) → M.toSubmoduleModel.endomorphismAlgebra)
    (Q : WittCoordinates.WittMultiIndex (slotDepth j) → ι → ι → Prop)
    (hF : ∀ h h', ∃ co : WittCoordinates.WittMultiIndex (slotDepth j) →₀ M.toSubmoduleModel.endomorphismAlgebra, (∀ I ∈ co.support, Q I h h') ∧
      ∀ ξ, G.π h' * F ξ * G.π h = evaluateAction co ξ) :
    ∃ co : WittCoordinates.WittMultiIndex (slotDepth j) →₀ M.toSubmoduleModel.endomorphismAlgebra, (∀ ξ, F ξ = evaluateAction co ξ) ∧
      ∀ I h h', G.π h' * co I * G.π h ≠ 0 → Q I h h' := by
  choose co supp val using hF
  have total : ∑ h ∈ G.π.support, G.π h = 1 := G.total
  have eq : ∀ ξ, F ξ = evaluateAction (∑ h' ∈ G.π.support, ∑ h ∈ G.π.support, co h h') ξ := fun ξ => by
    simp only [evaluateAction_sum, ← val, ← Finset.mul_sum, ← Finset.sum_mul, total, one_mul, mul_one]
  refine ⟨_, eq, fun I h h' ne => supp h h' I (Finsupp.mem_support_iff.2 ?_)⟩
  rwa [← coeff_of_block (fun ξ => by rw [← eq, val]) I]
end Poly

end LinearSystems.Coordinates.GaussianGrid.InducedOperators

end RationalAbcReading.LocalGeometry
