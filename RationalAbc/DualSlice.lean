import RationalAbc.IndicatorFrame

/-!
# Constructing a frame from points and hyperplanes

The archived centered point is half the box sum of a point and
the hyperplane with the same index. Our frame instead subtracts
half the common axis. These descriptions agree. It suffices to know
the diagonal decompositions for one companion of each index, as in
P.M37070 lines 293–302. In the projective line one may pair each
finite point with infinity, and infinity with zero.

Reading edition of Alpöge–Anonymous–Claude, project 11.
-/

open RationalAbcReading.Lifts RationalAbcReading.Lifts.MetricCone
open scoped NNReal
noncomputable section

namespace RationalAbcReading.Preliminary.Exchange

variable {p : ℕ} {S Z : Type} [MetricSpace Z] [MetricCone Z] [HadamardSpace Z]
  {D : S → ProfileDirection p Z} {χ : ℝ → ℝ≥0}

-- Project 11 · P.M37070 · lines 293–302
-- Project 11 · P.M47207 · lines 106–119
/-- Pairings on the point and hyperplane families for a fixed profile.
The off-diagonal pairing is minus the same-direction profile integral. -/
structure DualSlice (D : S → ProfileDirection p Z) (χ : ℝ → ℝ≥0) where
  hyperplane : S → Z
  axis : Z
  inverse : Z
  companion : ∀ v, ∃ w, v ≠ w ∧ axis = (D v).point χ ⊞₂ (D w).point χ ∧
    inverse = hyperplane w ⊞₂ hyperplane v
  norm : ∀ v, coneNorm (hyperplane v) = coneNorm ((D v).point χ)
  incident : ∀ {β}, ValidProfile p β → ∀ v, coneInner ((D v).point β) (hyperplane v) = 0
  transverse : ∀ {β}, ValidProfile p β → ∀ {v w}, v ≠ w →
    coneInner ((D v).point β) (hyperplane w) = -coneInner ((D v).point β) ((D v).point χ)
  orth : ∀ {v w}, v ≠ w → coneInner (hyperplane v) (hyperplane w) = 0

namespace DualSlice

-- The cancellation used twice in P.M37070 lines 327–341.
private theorem halve {n m x : Z} (opp : n ⊞₂ m = 0) (hx : IsConeOrthogonal n m x) :
    n ⊞₂ (1 / 2 : ℝ≥0) • (x ⊞₂ m) = (1 / 2 : ℝ≥0) • (n ⊞₂ x) := by
  have rev := (box_comm m n).trans opp
  have hn := opposite_self opp
  have cancel : (n ⊞₂ n) ⊞₂ (x ⊞₂ m) = n ⊞₂ x := by
    rw [← (hn.box opp hn).symm.box_assoc rev hx.symm, box_comm _ x,
      ← hx.box_assoc opp hn, (hx.box opp hn).undo opp, box_comm x n]
  have twice : (1 / 2 : ℝ≥0) • (n ⊞₂ n) = n := by
    rw [smul_box, box_smul_add, add_halves, one_smul]
  have eq := congrArg (fun z => (1 / 2 : ℝ≥0) • z) cancel
  rw [smul_box _ (n ⊞₂ n), twice] at eq
  exact eq

private theorem recombine {n m x : Z} (opp : n ⊞₂ m = 0) (hx : IsConeOrthogonal n m x) :
    (1 / 2 : ℝ≥0) • (x ⊞₂ n) ⊞₂ (1 / 2 : ℝ≥0) • (x ⊞₂ m) = x := by
  have hn := opposite_self opp
  have cancel : (x ⊞₂ n) ⊞₂ (x ⊞₂ m) = x ⊞₂ x := by
    rw [← (hx.box opp hn).symm.box_assoc ((box_comm _ _).trans opp) hx.symm,
      box_comm _ x, ← hx.box_assoc opp hx, (hx.box opp hx).undo opp]
  rw [← smul_box, cancel, smul_box, box_smul_add, add_halves, one_smul]

variable (A : DualSlice D χ) (hχ : ValidProfile p χ) (ort : OrthogonalDirections D)
  {v w : S}

-- Project 11 · P.M47207 · lines 55–60
def midpoint (v : S) := (1 / 2 : ℝ≥0) • ((D v).point χ ⊞₂ A.hyperplane v)

include hχ

theorem opposite (h : v ≠ w) : (D v).point χ ⊞₂ A.hyperplane w = 0 := by
  refine opposite_of_inner_le ?_ ?_
  · apply (sq_eq_sq₀ (coneNorm_nonneg _) (coneNorm_nonneg _)).mp
    rw [A.norm w, ← coneInner_self, ← coneInner_self, (D w).pairing hχ hχ, (D v).pairing hχ hχ]
  · rw [A.transverse hχ h, coneInner_self]

private theorem dual_parallel (h : v ≠ w) :
    IsConeOrthogonal ((D v).point χ) (A.hyperplane w) (A.hyperplane v) := by
  rw [IsConeOrthogonal, coneInner_comm (A.hyperplane v), A.incident hχ v, A.orth h, add_zero]

-- Project 11 · P.M37070 · lines 329–341
theorem midpoint_eq (v : S) :
    A.midpoint v = (D v).point χ ⊞₂ (1 / 2 : ℝ≥0) • A.inverse := by
  obtain ⟨w, h, _, top⟩ := A.companion v
  rw [top, box_comm (A.hyperplane w)]
  exact (halve (A.opposite hχ h) (A.dual_parallel hχ h)).symm

include ort

private theorem point_parallel {β} (hb : ValidProfile p β) (h : v ≠ w) :
    IsConeOrthogonal ((D w).point χ) (A.hyperplane v) ((D v).point β) := by
  rw [IsConeOrthogonal, ort h hb hχ, A.incident hb v, add_zero]

theorem midpoint_shift (v : S) :
    A.midpoint v ⊞₂ (1 / 2 : ℝ≥0) • A.axis = (D v).point χ := by
  obtain ⟨w, h, bot, _⟩ := A.companion v
  have rev := (box_comm _ _).trans (A.opposite hχ h.symm)
  rw [midpoint, bot]
  exact recombine rev (A.point_parallel hχ ort hχ h).symm

omit ort in
theorem midpoint_shift_inverse (v : S) :
    A.midpoint v ⊞₂ (1 / 2 : ℝ≥0) • A.inverse = A.hyperplane v := by
  obtain ⟨w, h, _, top⟩ := A.companion v
  rw [midpoint, box_comm ((D v).point χ), top, box_comm (A.hyperplane w)]
  exact recombine (A.opposite hχ h) (A.dual_parallel hχ h)

-- Project 11 · P.M37070 · lines 269–274
theorem midpoint_opposite (h : v ≠ w) : A.midpoint v ⊞₂ A.midpoint w = 0 := by
  have rev := (box_comm _ _).trans (A.opposite hχ h.symm)
  have opp := (opposite_sum rev (A.opposite hχ h)
    (A.point_parallel hχ ort hχ h).symm (A.dual_parallel hχ h.symm).symm).1
  rw [box_comm (A.hyperplane w) ((D w).point χ)] at opp
  exact opposite_smul opp _

-- Project 11 · P.M37070 · lines 316–326
private theorem axis_pair {β} (hb : ValidProfile p β) (v : S) :
    A.axis ⊞₂ A.inverse = 0 ∧ IsConeOrthogonal A.axis A.inverse ((D v).point β) := by
  obtain ⟨w, h, bot, top⟩ := A.companion v
  obtain ⟨opp, all⟩ := opposite_sum (A.opposite hχ h.symm) (A.opposite hχ h)
    (A.point_parallel hχ ort hχ h) (A.dual_parallel hχ h.symm)
  rw [bot, top]
  refine ⟨opp, all _ (A.point_parallel hχ ort hb h) ?_⟩
  rw [IsConeOrthogonal, A.transverse hb h, add_neg_cancel]

-- Project 11 · P.M47207 · lines 93–101
theorem decompose (h : v ≠ w) : A.axis = (D v).point χ ⊞₂ (D w).point χ := by
  let c : ℝ≥0 := 1 / 2
  have op := (A.axis_pair hχ ort hχ v).1
  have mem (i) : IsConeOrthogonal A.axis A.inverse (A.midpoint i) := by
    rw [A.midpoint_eq hχ i]
    exact (A.axis_pair hχ ort hχ i).2.box op
      ((opposite_self ((box_comm _ _).trans op)).symm.smul_right _)
  rw [← A.midpoint_shift hχ ort v, ← A.midpoint_shift hχ ort w,
    ← (((mem v).box op ((opposite_self op).smul_right c)).smul_left c).box_assoc
      (opposite_smul op c) ((mem w).smul_left c),
    IndicatorFrame.slide op (mem v) (mem w),
    (((mem v).box op (mem w)).translate_twice op c c).1,
    A.midpoint_opposite hχ ort h, show c + c = 1 from add_halves _, one_smul, zero_box]

/-- A frame with the same axis and opposite as the dual data. -/
def frame [Nonempty S] (valid : ValidProfile p χ) (orth : OrthogonalDirections D) : IndicatorFrame D χ where
  axis := A.axis
  inverse := A.inverse
  opposite := (A.axis_pair valid orth valid (Classical.arbitrary S)).1
  decompose := fun h => A.decompose valid orth h
  compatible := fun hb v => (A.axis_pair valid orth hb v).2

theorem frame_centered [Nonempty S] :
    (A.frame hχ ort).centered = A.midpoint :=
  funext fun v => (A.midpoint_eq hχ v).symm

end DualSlice

end RationalAbcReading.Preliminary.Exchange
