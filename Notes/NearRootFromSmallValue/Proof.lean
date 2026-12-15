import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
Project 04, P.M76559:23–42. When the norm of the value of a monic
polynomial is small, at least one of its roots must lie close to the
evaluation point. Keep the roots with multiplicity throughout.
-/

set_option autoImplicit false

namespace NearRootFromSmallValue

open Polynomial

/-- Apply the norm of evaluation to the monic factorization all at once. -/
private theorem normEvalEqProdRootDistance {p : ℂ[X]} (monic : p.Monic) (w : ℂ) :
    ‖p.eval w‖ = (p.roots.map (fun r => ‖r - w‖)).prod := by
  let normEval : ℂ[X] →*₀ ℝ :=
    (normHom : ℂ →*₀ ℝ).comp (Polynomial.evalRingHom w).toMonoidWithZeroHom
  have rootCount : p.roots.card = p.natDegree := IsAlgClosed.card_roots_eq_natDegree
  have factorization := prod_multiset_X_sub_C_of_monic_of_roots_card_eq monic rootCount
  have factorNorm (r : ℂ) : normEval (Polynomial.X - Polynomial.C r) = ‖r - w‖ := by
    change ‖(Polynomial.X - Polynomial.C r).eval w‖ = _
    rw [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, norm_sub_rev]
  calc
    ‖p.eval w‖ = normEval p := rfl
    _ = normEval (p.roots.map (fun r => Polynomial.X - Polynomial.C r)).prod :=
      congrArg normEval factorization.symm
    _ = (p.roots.map (fun r => ‖r - w‖)).prod := by
      simp only [map_multiset_prod, Multiset.map_map, Function.comp_def, factorNorm]

/-- If every root stays outside the open ball, the product of distances
is at least one factor of the radius for each root, with multiplicity. -/
private theorem radiusPowerLeNormEval {p : ℂ[X]} (monic : p.Monic) (w : ℂ) {δ : ℝ}
    (radiusNonnegative : 0 ≤ δ) (far : ∀ r ∈ p.roots, δ ≤ ‖r - w‖) :
    δ ^ p.natDegree ≤ ‖p.eval w‖ := by
  have rootCount : p.roots.card = p.natDegree := IsAlgClosed.card_roots_eq_natDegree
  calc
    δ ^ p.natDegree = (p.roots.map (fun _ => δ)).prod := by
      rw [Multiset.map_const', Multiset.prod_replicate, rootCount]
    _ ≤ (p.roots.map (fun r => ‖r - w‖)).prod :=
      Multiset.prod_map_le_prod_map₀ _ _ (fun _ _ => radiusNonnegative) far
    _ = ‖p.eval w‖ := (normEvalEqProdRootDistance monic w).symm

-- project-04 · P.M76559 · lines 23–42 · w697409 · adapted
/-- A small value forces a root strictly within the specified radius. -/
theorem existsRootNearOfSmallValue {p : ℂ[X]} (monic : p.Monic) (w : ℂ) {δ : ℝ}
    (radiusPositive : 0 < δ) (smallValue : ‖p.eval w‖ < δ ^ p.natDegree) :
    ∃ r, p.IsRoot r ∧ ‖r - w‖ < δ := by
  classical
  by_contra noNearbyRoot
  have far : ∀ r ∈ p.roots, δ ≤ ‖r - w‖ := by
    intro r belongsToRoots
    apply le_of_not_gt
    intro close
    exact noNearbyRoot ⟨r, (mem_roots monic.ne_zero).mp belongsToRoots, close⟩
  exact (not_lt_of_ge (radiusPowerLeNormEval monic w radiusPositive.le far)) smallValue

end NearRootFromSmallValue
