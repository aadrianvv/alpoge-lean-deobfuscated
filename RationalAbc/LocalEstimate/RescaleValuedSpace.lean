import RationalAbc.LocalEstimate.ValuedSubspaces
import RationalAbc.LocalEstimate.TraceSpace

/-!
# Scaling the length on a valued space

Multiplication of every relative length by a positive constant preserves
strictness, completeness and finiteness. To prove completeness, bound
the original supremum using the rescaled supremum and positivity.
The original limit now works after multiplying by the constant.

These are only the scaling sections of P.M29268 and P.M24813.
-/

noncomputable section

namespace RationalAbcReading.LocalGeometry

open LinearSystems.Coordinates.GaussianGrid LinearSystems.Coordinates.WittCoordinates

open LinearSystems.Coordinates (LatticeExpression)

-- Project 11 · P.M29268 · lines 7–39
section
open Filter Topology
open scoped NNReal ENNReal BigOperators
namespace LinearSystems.Subquotients
universe u
open SubmoduleModel SubmoduleModel.Sub
variable {R : Type} [CommRing R]

theorem measured_rescale (M : MeasuredSystem.{u} R) (c : ℝ≥0) : IsMeasuredSystem M.toSubmoduleModel fun A B => c * M.rel A B where
  relative_zero h := by rw [M.relative_zero h, mul_zero]
  rel_inf_right_eq A B := by rw [M.rel_inf_right_eq]
  rel_add h h' := by rw [M.rel_add h h', mul_add]
  rel_map t A B := by rw [M.rel_map]

private theorem iSup_ne_top_of_rescale {c : ℝ≥0} (hc : c ≠ 0) {f : ℕ → ℝ≥0∞} (h : (⨆ n, c * f n) ≠ ∞) :
    (⨆ n, f n) ≠ ∞ := fun e => h (by rw [← ENNReal.mul_iSup, e, ENNReal.mul_top (by simpa using hc)])

private theorem tendsto_rescale_zero (c : ℝ≥0) {f : ℕ → ℝ≥0∞} (h : Tendsto f atTop (𝓝 0)) :
    Tendsto (fun n => c * f n) atTop (𝓝 0) := by
  simpa using ENNReal.Tendsto.const_mul h (Or.inr (ENNReal.coe_ne_top (r := c)))

theorem complete_rescale (M : ValuedSpace.{u} R) (c : ℝ≥0) (hc : c ≠ 0) (h) :
    IsStrictCompleteFinite (MeasuredSystem.ofLaws M.toSubmoduleModel (fun A B => c * M.rel A B) h) where
  strict e := M.strict ((mul_eq_zero.1 e).resolve_left (by simpa using hc))
  complete :=
    { up A hA hb := by
        obtain ⟨B, h₀, lim⟩ := M.complete.up A hA (iSup_ne_top_of_rescale hc hb)
        exact ⟨B, fun n => mul_eq_zero_of_right _ (h₀ n), tendsto_rescale_zero c lim⟩
      down A hA hb := by
        obtain ⟨B, h₀, lim⟩ := M.complete.down A hA (iSup_ne_top_of_rescale hc hb)
        exact ⟨B, fun n => mul_eq_zero_of_right _ (h₀ n), tendsto_rescale_zero c lim⟩ }
  fin := ENNReal.mul_ne_top ENNReal.coe_ne_top M.fin
end LinearSystems.Subquotients
end

-- Project 11 · P.M24813 · lines 9–26
section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
namespace LinearSystems
universe u

namespace ValuedSpace
variable {R : Type} [CommRing R]
theorem measured_rescale (M : ValuedSpace.{u} R) (c : ℝ≥0) : IsMeasuredSystem M.toSubmoduleModel fun A B => c * M.rel A B :=
  Subquotients.measured_rescale M.toMeasuredSystem c
theorem complete_rescale (M : ValuedSpace.{u} R) (c : ℝ≥0) (hc : c ≠ 0) :
    IsStrictCompleteFinite (MeasuredSystem.ofLaws M.toSubmoduleModel (fun A B => c * M.rel A B) (measured_rescale M c)) :=
  Subquotients.complete_rescale M c hc _
def rescale (M : ValuedSpace.{u} R) (c : ℝ≥0) (hc : c ≠ 0) : ValuedSpace.{u} R :=
  ValuedSpace.ofLaws (MeasuredSystem.ofLaws M.toSubmoduleModel (fun A B => c * M.rel A B) (measured_rescale M c)) (complete_rescale M c hc)
theorem length_rescale (M : ValuedSpace.{u} R) (c : ℝ≥0) (hc : c ≠ 0) {ι : Type} [Fintype ι] (S : M.Sub ι) :
    subspaceLength (M := M.rescale c hc) S = c * subspaceLength S := ENNReal.toReal_mul
end ValuedSpace
end LinearSystems
end

end RationalAbcReading.LocalGeometry
