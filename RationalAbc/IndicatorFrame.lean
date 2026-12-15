import RationalAbc.ProfileDirections
import RationalAbc.InterpolationShift

/-!
# Centering a projective family on one profile

Each pair of distinct points on the same profile has a common sum V.
If V has an opposite W and the relevant points have cancelling pairings
against V and W, adding half of W subtracts the common half of V.
Distinct centered points are then opposite. A point on a disjoint profile
pairs to zero with every centered point.

This uses only the common-axis part of the archived geometry. Centering by
translation avoids introducing a second family of hyperplane profiles.

Reading edition of Alpöge–Anonymous–Claude, project 11.
-/

open MeasureTheory RationalAbcReading.Lifts RationalAbcReading.Lifts.MetricCone
open scoped NNReal
noncomputable section

namespace RationalAbcReading.Preliminary.Exchange

variable {p : ℕ} {S Z : Type} [MetricSpace Z] [MetricCone Z] [HadamardSpace Z]
  {D : S → ProfileDirection p Z} {χ β : ℝ → ℝ≥0}

-- Project 11 · P.M47207 · lines 106–109
def OrthogonalDirections (D : S → ProfileDirection p Z) : Prop :=
  ∀ {v w}, v ≠ w → ∀ {a b}, ValidProfile p a → ValidProfile p b →
    coneInner ((D v).point a) ((D w).point b) = 0

-- Project 11 · P.M47207 · lines 76–101
/-- Common-axis data for one profile. In the archive the two points
are V and V′. Compatibility of any other profile with this pair is
the middle assertion of the lemma on lines 86–92. -/
structure IndicatorFrame (D : S → ProfileDirection p Z) (χ : ℝ → ℝ≥0) where
  axis : Z
  inverse : Z
  opposite : axis ⊞₂ inverse = 0
  decompose : ∀ {v w}, v ≠ w → axis = (D v).point χ ⊞₂ (D w).point χ
  compatible : ∀ {β}, ValidProfile p β → ∀ v, IsConeOrthogonal axis inverse ((D v).point β)

namespace IndicatorFrame

variable (F : IndicatorFrame D χ) {v w : S}

-- Project 11 · P.M47207 · lines 174–177
theorem slide {n n' x y : Z} (hn : n ⊞₂ n' = 0)
    (hx : IsConeOrthogonal n n' x) (hy : IsConeOrthogonal n n' y) (c : ℝ≥0) :
    x ⊞₂ c • n ⊞₂ y = x ⊞₂ y ⊞₂ c • n := by
  rw [box_comm _ y, box_comm x y, (hy.smul_left c).box_assoc (opposite_smul hn c) (hx.smul_left c)]

-- Project 11 · P.M47207 · lines 81–87
def centered (v : S) := (D v).point χ ⊞₂ (1 / 2 : ℝ≥0) • F.inverse

theorem reverse : F.inverse ⊞₂ F.axis = 0 := (box_comm _ _).trans F.opposite

theorem parallel (hχ : ValidProfile p χ) (v : S) :
    IsConeOrthogonal F.axis F.inverse (F.centered v) :=
  (F.compatible hχ v).box F.opposite ((opposite_self F.reverse).symm.smul_right _)

theorem uncenter (hχ : ValidProfile p χ) (v : S) :
    F.centered v ⊞₂ (1 / 2 : ℝ≥0) • F.axis = (D v).point χ :=
  ((F.compatible hχ v).symm.smul_left _).undo (opposite_smul F.reverse _)

-- Project 11 · P.M47207 · lines 79–85, 93–101
/-- Subtracting two half axes cancels the whole sum. -/
theorem centered_opposite (hχ : ValidProfile p χ) (h : v ≠ w) :
    F.centered v ⊞₂ F.centered w = 0 := by
  let a : ℝ≥0 := 1 / 2
  have hv := (F.compatible hχ v).symm
  have hw := (F.compatible hχ w).symm
  change F.centered v ⊞₂ ((D w).point χ ⊞₂ a • F.inverse) = 0
  rw [← ((F.parallel hχ v).symm.smul_left a).box_assoc (opposite_smul F.reverse a) (hw.smul_left a)]
  unfold centered
  rw [slide F.reverse hv hw, ((hv.box F.reverse hw).translate_twice F.reverse a a).1,
    show a + a = 1 from add_halves _, one_smul, ← F.decompose h, F.opposite]

-- Project 11 · P.M47207 · lines 120–133, 146–150
/-- Pair against the whole axis in a plane containing the test direction.
Its two coordinates are orthogonal, so the product formula computes
the pairing exactly, even though general box sums need not be additive. -/
theorem disjoint [Nontrivial S] (orth : OrthogonalDirections D) (hχ : ValidProfile p χ)
    (hb : ValidProfile p β) (hz : ∀ μ, β μ * χ μ = 0) (v w : S) :
    coneInner ((D v).point β) (F.centered w) = 0 := by
  have same : coneInner ((D v).point β) ((D v).point χ) = 0 := by
    rw [(D v).pairing hb hχ]
    simp only [← NNReal.coe_mul, hz, NNReal.coe_zero, integral_zero]
  have cross : coneInner ((D v).point β) ((D w).point χ) = 0 := by
    by_cases h : v = w
    · subst w; exact same
    · exact orth h hb hχ
  obtain ⟨u, hu⟩ := exists_ne v
  have ax : coneInner ((D v).point β) F.axis = 0 := by
    have e := (D v).range_cone.product_inner (D u).range_cone
      (by rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb', rfl⟩; exact orth hu.symm ha hb')
      ⟨β, hb, rfl⟩ ⟨χ, hχ, rfl⟩ ((D u).range_cone.zero) ⟨χ, hχ, rfl⟩
    rw [box_zero, same, coneInner_zero_left, add_zero] at e
    rw [F.decompose hu.symm]
    exact e
  have inv := F.compatible hb v
  rw [IsConeOrthogonal, ax, zero_add] at inv
  rw [centered, ((F.compatible hχ w).symm.smul_left _).pair_shift
    (opposite_smul F.reverse _) ((F.compatible hb v).symm.smul_left _),
    coneInner_smul_right, cross, inv, mul_zero, add_zero]

end IndicatorFrame

end RationalAbcReading.Preliminary.Exchange
