import RationalAbc.SharpProbe
import RationalAbc.LocalEstimate.FiltrationIdentities

/-!
# Transporting the projective interpolation formula

An exact formula for one family of directions can be transferred to
a limit of such families. Perturbing directions by ε changes the
input at node v by at most ω(v)ε and the selected output by at most
gain times ε. No continuity of the selected direction is required.

Two more operations preserve the argument. Scaling the family down
by p^j amounts to scaling the weights, and an approximate identity
in an extension descends along a compatible lattice embedding.

Reading edition of Alpöge–Anonymous–Claude, project 11.
-/

open Filter Topology RationalAbcReading.Lifts RationalAbcReading.Lifts.MetricCone
open RationalAbcReading.LocalGeometry.LinearSystems
open scoped NNReal
noncomputable section

namespace RationalAbcReading.Preliminary.Exchange
open ProjectiveScore

variable {p : ℕ} [Fact p.Prime] {K Z Y : Type}
  [MetricSpace Z] [MetricCone Z] [HadamardSpace Z] [MetricSpace Y] [MetricCone Y]
  (J : ProjectiveInterpolation K Z Y) (e : OnePoint (ZMod p) ↪ OnePoint K)

namespace ProjectiveInterpolation

-- Project 11 · P.M65763 · lines 15–20
/-- The background values come from B. Only the prime-field nodes
are constrained. The weights on the rest of the line do not matter. -/
structure TransferLaw (L : OnePoint K → Z) (B : Set Z) : Prop where
  fibre : ∀ (N : Finset (OnePoint (ZMod p))) (y : OnePoint K → Z), (∀ v ∈ N, y (e v) ∈ B) →
    ∀ (ω : OnePoint (ZMod p) → ℝ≥0) (w : OnePoint K → ℝ≥0), (∀ v ∈ N, w (e v) = ω v) → ∀ s,
      J.interpolate (N.map e) (fun v => w v • L v ⊞₂ y v) (e s) =
        limitingGain N ω • L (e (limitingMap N ω s)) ⊞₂ J.interpolate (N.map e) y (e s)
  cancels : ∀ y ∈ B, ∀ s t, s ≠ t → IsConeOrthogonal (L (e s)) (L (e t)) y

-- Project 11 · P.M65763 · lines 22–28
structure TransferError (L : OnePoint K → Z) (B : Set Z) (ε : ℝ) : Prop where
  fibre : ∀ (N : Finset (OnePoint (ZMod p))) (y : OnePoint K → Z), (∀ v ∈ N, y (e v) ∈ B) →
    ∀ (ω : OnePoint (ZMod p) → ℝ≥0) (w : OnePoint K → ℝ≥0), (∀ v ∈ N, w (e v) = ω v) → ∀ s,
      dist (J.interpolate (N.map e) (fun v => w v • L v ⊞₂ y v) (e s))
        (limitingGain N ω • L (e (limitingMap N ω s)) ⊞₂ J.interpolate (N.map e) y (e s)) ≤
        ((∑ v ∈ N, (ω v : ℝ)) + limitingGain N ω) * ε
  cancels : ∀ y ∈ B, ∀ s t, s ≠ t →
    |coneInner y (L (e s)) + coneInner y (L (e t))| ≤ 2 * coneNorm y * ε

-- Project 11 · P.M65763 · lines 30–38
private theorem nonpos_of_all_errors {x c : ℝ} (h : ∀ ε > 0, x ≤ c * ε) : x ≤ 0 := by
  have lim : Tendsto (fun ε : ℝ => c * ε) (𝓝[>] 0) (𝓝 0) := by
    simpa using ((continuous_const_mul c).tendsto 0).mono_left nhdsWithin_le_nhds
  exact ge_of_tendsto lim (eventually_nhdsWithin_of_forall h)

variable {J e} {L L' : OnePoint K → Z} {B B' : Set Z} {ε : ℝ}

theorem TransferLaw.of_errors (h : ∀ ε > 0, J.TransferError e L B ε) : J.TransferLaw e L B :=
  ⟨fun N y hy ω w hw s => dist_le_zero.1
    (nonpos_of_all_errors fun ε hε => (h ε hε).fibre N y hy ω w hw s),
   fun y hy s t ne => abs_nonpos_iff.1
    (nonpos_of_all_errors fun ε hε => (h ε hε).cancels y hy s t ne)⟩

-- Project 11 · P.M65763 · lines 40–55
theorem TransferLaw.approx (h : J.TransferLaw e L' B) (four : J.FourPointProbe)
    (close : ∀ s, dist (L' (e s)) (L (e s)) ≤ ε) : J.TransferError e L B ε where
  fibre N y hy ω w hw s := by
    have near : ∀ (a : ℝ≥0) v z, dist (a • L' (e v) ⊞₂ z) (a • L (e v) ⊞₂ z) ≤ a * ε :=
      fun a v z => (dist_box_le _ _ _ _).trans (by
        rw [dist_self, add_zero, MetricCone.dist_smul]
        exact mul_le_mul_of_nonneg_left (close v) a.coe_nonneg)
    have step := J.sharp_dist four (N.map e) (fun v => w v • L' v ⊞₂ y v)
      (fun v => w v • L v ⊞₂ y v) (e s)
    rw [Finset.sum_map, h.fibre N y hy ω w hw s] at step
    refine (dist_triangle_left _ _ _).trans
      ((add_le_add (step.trans ?_) (near _ _ _)).trans_eq (add_mul _ _ _).symm)
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun v hv => hw v hv ▸ near _ _ _
  cancels y hy s t ne := by
    have diff : ∀ v, |coneInner y (L' (e v)) - coneInner y (L (e v))| ≤ coneNorm y * ε :=
      fun v => (abs_coneInner_sub_le _ _ _).trans
        (mul_le_mul_of_nonneg_left (close v) (coneNorm_nonneg y))
    have zero : coneInner y (L' (e s)) + coneInner y (L' (e t)) = 0 := h.cancels y hy s t ne
    rw [abs_le]
    constructor <;> linarith [abs_le.1 (diff s), abs_le.1 (diff t)]

-- Project 11 · P.M65763 · lines 57–66
/-- The only interpolation assumption on the extension is that
evaluation of the interpolant commutes with the embedding. -/
theorem TransferError.descend {A A' Y' : Type} [CompleteValuedLattice A] [CompleteValuedLattice A']
    [MetricSpace Y'] [MetricCone Y']
    {I : ProjectiveInterpolation K (LatticeFiltration A) Y}
    {I' : ProjectiveInterpolation K (LatticeFiltration A') Y'}
    (f : A →o A') (hv : ∀ x, val (f x) = val x) (ht : f ⊤ = ⊤)
    (hi : ∀ x y, f (x ⊓ y) = f x ⊓ f y)
    (compat : ∀ N z s, I'.interpolate N (fun v => LatticeFiltration.mapPreserving f hv ht (z v)) s =
      LatticeFiltration.mapPreserving f hv ht (I.interpolate N z s))
    {D : OnePoint K → LatticeFiltration A} {U : Set (LatticeFiltration A)}
    (h : I'.TransferError e (fun v => LatticeFiltration.mapPreserving f hv ht (D v))
      (LatticeFiltration.mapPreserving f hv ht '' U) ε) : I.TransferError e D U ε where
  fibre N y hy ω w hw s := by
    rw [← (LatticeFiltration.isometry_mapPreserving f hv ht hi).dist_eq]
    simp only [← compat, LatticeFiltration.mapPreserving_box f hv ht hi,
      LatticeFiltration.mapPreserving_smul]
    exact h.fibre N _ (fun v hv' => ⟨_, hy v hv', rfl⟩) ω w hw s
  cancels y hy s t ne := by
    have bound := h.cancels _ ⟨y, hy, rfl⟩ s t ne
    rwa [LatticeFiltration.coneInner_mapPreserving f hv ht hi,
      LatticeFiltration.coneInner_mapPreserving f hv ht hi, coneNorm,
      ← LatticeFiltration.mapPreserving_zero f hv ht,
      (LatticeFiltration.isometry_mapPreserving f hv ht hi).dist_eq] at bound

-- Project 11 · P.M65763 · lines 68–69
theorem TransferLaw.restrict (h : J.TransferLaw e L B) (sub : B' ⊆ B) : J.TransferLaw e L B' :=
  ⟨fun N y hy => h.fibre N y fun v hv => sub (hy v hv), fun y hy => h.cancels y (sub hy)⟩

-- Project 11 · P.M65763 · lines 71–82
theorem response_mul_prime_pow (N : Finset (OnePoint (ZMod p))) (ω : OnePoint (ZMod p) → ℝ≥0)
    (j : ℕ) : limitingGain N (fun v => p ^ j * ω v) = p ^ j * limitingGain N ω ∧
      (0 < limitingGain N ω → limitingMap N (fun v => p ^ j * ω v) = limitingMap N ω) := by
  induction j with
  | zero => simp
  | succ j ih =>
    obtain ⟨gain_eq, line⟩ := response_mul_prime N fun v => p ^ j * ω v
    simp only [pow_succ', mul_assoc]
    refine ⟨by rw [gain_eq, ih.1], fun pos => (line ?_).trans (ih.2 pos)⟩
    rw [ih.1]
    exact mul_pos (pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) j) pos

-- Project 11 · P.M65763 · lines 84–96
theorem TransferLaw.rescale (h : J.TransferLaw e L B) (j : ℕ) :
    J.TransferLaw e (fun v => ((p : ℝ≥0) ^ j)⁻¹ • L v) B where
  fibre N y hy ω w hw s := by
    have ne : (p : ℝ≥0) ^ j ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)
    obtain ⟨gain_eq, line⟩ := response_mul_prime_pow N (fun v => ω v * ((p : ℝ≥0) ^ j)⁻¹) j
    simp only [mul_comm (ω _), mul_inv_cancel_left₀ ne] at gain_eq line
    simp only [← mul_smul, mul_comm (w _)]
    rw [h.fibre N y hy (fun v => ((p : ℝ≥0) ^ j)⁻¹ * ω v) _
      (fun v hv => by rw [hw v hv]) s, gain_eq, mul_comm (_ ^ j), mul_inv_cancel_right₀ ne]
    rcases eq_zero_or_pos (limitingGain N fun v => ((p : ℝ≥0) ^ j)⁻¹ * ω v) with zero | pos
    · rw [zero, MetricCone.zero_smul', MetricCone.zero_smul']
    · rw [line pos]
  cancels y hy s t ne := (h.cancels y hy s t ne).smul_left _

end ProjectiveInterpolation
end RationalAbcReading.Preliminary.Exchange
