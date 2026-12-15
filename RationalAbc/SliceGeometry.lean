import RationalAbc.IndicatorFrame

/-!
# Norms on a centered slice

All directions on one profile have the same norm. In each two-direction
plane the common axis is the diagonal, so its squared norm is twice
that of a point. Subtracting half this axis leaves a perpendicular
component of half the original squared norm.

Reading edition of Alpöge–Anonymous–Claude, project 11.
-/

open MeasureTheory RationalAbcReading.Lifts RationalAbcReading.Lifts.MetricCone
open scoped NNReal
noncomputable section

namespace RationalAbcReading.Preliminary.Exchange

variable {p : ℕ} {S Z : Type} [MetricSpace Z] [MetricCone Z] [HadamardSpace Z]
  {D : S → ProfileDirection p Z} {χ β : ℝ → ℝ≥0}

omit [HadamardSpace Z] in
theorem ProfileDirection.same_norm (D E : ProfileDirection p Z) (hχ : ValidProfile p χ) :
    coneNorm (D.point χ) = coneNorm (E.point χ) := by
  apply (sq_eq_sq₀ (coneNorm_nonneg _) (coneNorm_nonneg _)).mp
  rw [← coneInner_self, ← coneInner_self, D.pairing hχ hχ, E.pairing hχ hχ]

namespace IndicatorFrame

variable [Nontrivial S] (F : IndicatorFrame D χ)
  (orth : OrthogonalDirections D) (hχ : ValidProfile p χ)

include orth hχ

-- Project 11 · P.M47207 · lines 93–109
theorem axis_geometry (v : S) :
    coneNorm F.axis ^ 2 = 2 * coneNorm ((D v).point χ) ^ 2 ∧
    coneInner ((D v).point χ) F.axis = coneNorm ((D v).point χ) ^ 2 := by
  obtain ⟨w, hw⟩ := exists_ne v
  rw [F.decompose hw.symm]
  have norm := (D w).same_norm (D v) hχ
  have sq : coneNorm ((D v).point χ ⊞₂ (D w).point χ) ^ 2 =
      2 * coneNorm ((D v).point χ) ^ 2 := by
    rw [coneNorm_box_sq, orth hw.symm hχ hχ, norm]
    ring
  refine ⟨sq, ?_⟩
  rw [coneInner, sq, dist_self_box, norm]
  ring

-- Project 11 · P.M37070 · lines 303–314
theorem centered_geometry (v : S) :
    coneInner F.axis (F.centered v) = 0 ∧
    2 * coneNorm (F.centered v) ^ 2 = coneNorm ((D v).point χ) ^ 2 := by
  obtain ⟨sq, coord⟩ := F.axis_geometry orth hχ v
  have point := F.uncenter hχ v
  have test := congrArg (coneInner F.axis) point
  rw [(F.parallel hχ v).pair_box F.opposite ((opposite_self F.opposite).smul_right _),
    coneInner_smul_right, coneInner_self, coneInner_comm F.axis ((D v).point χ), coord, sq] at test
  have orthogonal : coneInner F.axis (F.centered v) = 0 := by push_cast at test; linarith
  have norm := congrArg (fun x => coneNorm x ^ 2) point
  rw [coneNorm_box_sq, coneNorm_smul, coneInner_smul_right, coneInner_comm _ F.axis,
    orthogonal] at norm
  push_cast at norm
  exact ⟨orthogonal, by linarith⟩

theorem axis_nonneg (hb : ValidProfile p β) (v : S) : 0 ≤ coneInner ((D v).point β) F.axis := by
  obtain ⟨w, hw⟩ := exists_ne v
  rw [F.decompose hw.symm]
  refine le_trans ?_ (coneInner_add_le_box _ _ _)
  rw [orth hw.symm hb hχ, add_zero, (D v).pairing hb hχ]
  exact integral_nonneg fun _ => by positivity

end IndicatorFrame

end RationalAbcReading.Preliminary.Exchange
