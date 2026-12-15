import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.Order.IntermediateValue

/-!
# Why the torus minimum cannot turn negative after the cutoff

If the minimum is zero, the relation `value x = 0 ∨ equation x (value x) = 0`
and a nonzero constant term prevent the root branch from approaching it.
Thus a zero minimum stays zero nearby. The nonnegative set is then both
open and closed in the connected open ray, and the eventual sign fills the ray.
-/

namespace SkolemPositivityTeaching

open Filter Topology

-- Project 03 · P.M82547 · lines 7–16 · w916878 · adapted
/-- Near a zero where the equation does not vanish at zero, the graph stays off
the equation's zero set, so the root-or-zero condition forces the zero branch. -/
theorem rootBranchIsLocallyZero {value : ℝ → ℝ} {equation : ℝ → ℝ → ℂ} {x₀ : ℝ}
    (valueContinuous : ContinuousAt value x₀)
    (equationContinuous : ContinuousAt (Function.uncurry equation) (x₀, 0))
    (equationNonzero : equation x₀ 0 ≠ 0)
    (rootOrZero : ∀ᶠ x in 𝓝 x₀, value x = 0 ∨ equation x (value x) = 0)
    (valueZero : value x₀ = 0) : ∀ᶠ x in 𝓝 x₀, value x = 0 := by
  have graphContinuous : ContinuousAt (fun x => (x, value x)) x₀ :=
    continuousAt_id.prodMk valueContinuous
  have equationContinuousAtGraph :
      ContinuousAt (Function.uncurry equation) (x₀, value x₀) := by
    simpa only [valueZero] using equationContinuous
  have alongGraphContinuous : ContinuousAt (fun x => equation x (value x)) x₀ :=
    equationContinuousAtGraph.comp (f := fun x => (x, value x)) graphContinuous
  have graphNonzero : equation x₀ (value x₀) ≠ 0 := by
    simpa only [valueZero] using equationNonzero
  filter_upwards [rootOrZero, alongGraphContinuous.eventually_ne graphNonzero]
    with x alternative noRoot
  exact alternative.resolve_right noRoot

-- Project 03 · P.M82547 · lines 18–71 · w673473 · adapted
/-- The nonnegative locus is clopen within the ray: positivity is open by
continuity, and a zero is interior by the local zero-branch result. -/
theorem propagateNonnegativityAlongOpenRay {value : ℝ → ℝ}
    {equation : ℝ → ℝ → ℂ} {cutoff : ℝ}
    (valueContinuous : ContinuousOn value (Set.Ioi cutoff))
    (equationContinuous : ∀ x, cutoff < x →
      ContinuousAt (Function.uncurry equation) (x, 0))
    (equationNonzero : ∀ x, cutoff < x → equation x 0 ≠ 0)
    (rootOrZero : ∀ x, cutoff < x → value x = 0 ∨ equation x (value x) = 0)
    (eventuallyNonnegative : ∀ᶠ x in atTop, 0 ≤ value x) {x : ℝ}
    (xAfterCutoff : cutoff < x) : 0 ≤ value x := by
  have : PreconnectedSpace (Set.Ioi cutoff) :=
    Subtype.preconnectedSpace isPreconnected_Ioi
  let valueOnRay : Set.Ioi cutoff → ℝ := fun y => value (y : ℝ)
  let nonnegative : Set (Set.Ioi cutoff) := {y | 0 ≤ valueOnRay y}
  have continuousOnRay : Continuous valueOnRay :=
    continuousOn_iff_continuous_domRestrict.mp valueContinuous
  have nonnegativeClosed : IsClosed nonnegative :=
    isClosed_Ici.preimage continuousOnRay
  have nonnegativeOpen : IsOpen nonnegative := by
    rw [isOpen_iff_mem_nhds]
    intro y yNonnegative
    have rayNear : Set.Ioi cutoff ∈ 𝓝 (y : ℝ) := isOpen_Ioi.mem_nhds y.property
    have continuousAtY : ContinuousAt value (y : ℝ) :=
      valueContinuous.continuousAt rayNear
    have nonnegativeNear : ∀ᶠ z : ℝ in 𝓝 (y : ℝ), 0 ≤ value z := by
      have valueNonnegative : 0 ≤ value (y : ℝ) := yNonnegative
      rcases valueNonnegative.eq_or_lt with zero | positive
      · have rootOrZeroNear :
            ∀ᶠ z : ℝ in 𝓝 (y : ℝ), value z = 0 ∨ equation z (value z) = 0 := by
          filter_upwards [rayNear] with z zAfterCutoff
          exact rootOrZero z zAfterCutoff
        exact (rootBranchIsLocallyZero continuousAtY
          (equationContinuous _ y.property) (equationNonzero _ y.property)
          rootOrZeroNear zero.symm).mono fun _ hz => hz.ge
      · exact (continuousAtY.eventually (lt_mem_nhds positive)).mono fun _ hz => hz.le
    exact continuous_subtype_val.continuousAt.eventually nonnegativeNear
  obtain ⟨start, nonnegativeAfterStart⟩ := eventually_atTop.1 eventuallyNonnegative
  let laterPoint : Set.Ioi cutoff := ⟨max start x, xAfterCutoff.trans_le (le_max_right _ _)⟩
  have nonnegativeNonempty : nonnegative.Nonempty :=
    ⟨laterPoint, nonnegativeAfterStart _ (le_max_left _ _)⟩
  have allNonnegative : nonnegative = Set.univ :=
    (show IsClopen nonnegative from ⟨nonnegativeClosed, nonnegativeOpen⟩).eq_univ
      nonnegativeNonempty
  have atX : (⟨x, xAfterCutoff⟩ : Set.Ioi cutoff) ∈ nonnegative := by
    rw [allNonnegative]
    exact Set.mem_univ _
  exact atX

end SkolemPositivityTeaching
