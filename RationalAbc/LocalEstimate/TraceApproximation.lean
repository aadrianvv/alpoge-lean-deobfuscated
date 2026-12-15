import RationalAbc.LocalEstimate.TraceGrid

/-!
# Moving from a uniform finite lift to approximate actions

Project 11, P.M73290. Reading of Alpöge–Anonymous–Claude.
Choose the tolerance s for the finite lift at defect c + 1. Then
D ≥ s + c + 1 gives room for both the lift error and the rounding
error in the scale p^D. A block at d is near the traced sample if
all coordinate errors are at most 2. Both inclusions in the lift
law use that same neighbourhood.

The final movement estimate has a separate margin 3. It allows for
the cost c / p^D in the integer action and a rounding error at most 2.
The result is conditional on a uniform finite lift and on stability
of traced cells. TraceCells supplies the latter.
-/

noncomputable section

namespace RationalAbcReading.LocalGeometry

open Filter MeasureTheory
open scoped NNReal BigOperators
namespace PrimeGeometry.Estimates
open LinearSystems LinearSystems.ValuedSpace LinearSystems.SubmoduleModel LinearSystems.Coordinates.GaussianGrid

variable {B : Type} [Fintype B] [DecidableEq B] {p : ℕ} [Fact p.Prime] {j : B → ℕ}
  {Ω : ValuedSpace.{0} (PrimeFieldClosure p)} {κ : ℝ}

private theorem cell_le_of_subset (X : GaussianModel p Ω j κ) {E F : Set (PairSample B)} (hE : MeasurableSet E)
    (hF : MeasurableSet F) (h : E ⊆ F) : X.C.cell E ≤ X.C.cell F :=
  X.C.cell_mono_ae hE hF h.eventuallyLE

private theorem trace_le_on_strip (X : GaussianModel p Ω j κ) (P : BoxParameters) {E F : Set (PairSample B)} (hE : MeasurableSet E)
    (hF : MeasurableSet F) (h : E ∩ P.truncatedStrip ⊆ F) : X.traceCell P (X.C.cell E) ≤ X.traceCell P (X.C.cell F) := by
  have hM : MeasurableSet (P.outerRegion : Set (PairSample B)) := P.measurable_outerRegion
  have hK := hM.diff P.measurable_truncatedStrip
  rw [InducedOperators.trace_le_iff, GaussianModel.M, GaussianModel.liftBase, ← X.C.cellInter _ _ hE hM,
    ← X.C.cellInter _ _ hF hM, ← X.C.cellUnion _ _ (hF.inter hM) hK]
  refine cell_le_of_subset X (hE.inter hM) ((hF.inter hM).union hK) fun ω hω => ?_
  by_cases hR : ω ∈ P.truncatedStrip
  exacts [Or.inl ⟨h ⟨hω.1, hR⟩, hω.2⟩, Or.inr ⟨hω.2, hR⟩]

omit [Fintype B] [DecidableEq B] [Fact p.Prime] in
private theorem measurableSet_labels [Finite B] (P : BoxParameters) (D : ℕ) (H : Set (B → ℕ)) :
    MeasurableSet {ω : PairSample B | ∃ h ∈ H, ∀ β, GaussianModel.gridIndex (p := p) P D ω β = h β} := by
  have m : Measurable (GaussianModel.gridIndex (p := p) P D : PairSample B → B → ℤ) :=
    Measurable.of_eval fun β => (((measurable_pi_apply β).fst).mul_const _).floor.const_sub _
  exact m (MeasurableSet.of_discrete (s := {k | ∃ h ∈ H, ∀ β, k β = (h β : ℤ)}))

omit [Fintype B] [DecidableEq B] [Fact p.Prime] in
private theorem exists_label_on_strip (P : BoxParameters) (D : ℕ) {ω : PairSample B} (hω : ω ∈ P.truncatedStrip) :
    ∃ h : B → ℕ, ∀ β, GaussianModel.gridIndex (p := p) P D ω β = h β := by
  have hq : (0 : ℝ) ≤ (p : ℝ) ^ D := by positivity
  refine ⟨fun β => (GaussianModel.gridIndex (p := p) P D ω β).toNat, fun β => ?_⟩
  have hWitness := hω.1 β
  have hx := hω.2 β
  simp only [pairSum] at hWitness
  have : ⌊(ω β).1 * (p : ℝ) ^ D⌋ ≤ ⌊(P.A + P.Δ) * (p : ℝ) ^ D⌋ :=
    Int.floor_mono (mul_le_mul_of_nonneg_right (by linarith [hWitness.2, hx.1]) hq)
  simp only [GaussianModel.gridIndex]
  omega

omit [Fintype B] [DecidableEq B] [Fact p.Prime] in
private theorem label_rounding_error (P : BoxParameters) (D : ℕ) {ω : PairSample B} {β : B} {h : ℕ}
    (e : GaussianModel.gridIndex (p := p) P D ω β = h) : |P.y ω β * (p : ℝ) ^ D - h| < 1 := by
  have e' : ((⌊(P.A + P.Δ) * (p : ℝ) ^ D⌋ : ℝ) - ⌊(ω β).1 * (p : ℝ) ^ D⌋) = h := by
    simpa only [GaussianModel.gridIndex, Int.cast_sub, Int.cast_natCast] using congrArg ((↑) : ℤ → ℝ) e
  rw [← e', BoxParameters.y, sub_mul, abs_lt]
  constructor <;> linarith [Int.floor_le ((P.A + P.Δ) * (p : ℝ) ^ D),
    Int.lt_floor_add_one ((P.A + P.Δ) * (p : ℝ) ^ D), Int.floor_le ((ω β).1 * (p : ℝ) ^ D),
    Int.lt_floor_add_one ((ω β).1 * (p : ℝ) ^ D)]

omit [Fintype B] [DecidableEq B] in
private theorem label_le_scaledCoordinate (D : ℕ) {d : B → ℕ} {β : B} {h c : ℕ}
    (l : h * p ^ j β ≤ d β + c * p ^ j β) :
    (h : ℝ) ≤ Coordinates.GaussianGrid.scaledCoordinate p j D d β * (p : ℝ) ^ D + c := by
  have hp : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
  have e : (Coordinates.GaussianGrid.scaledCoordinate p j D d β * (p : ℝ) ^ D + c) * (p : ℝ) ^ j β =
      d β + c * (p : ℝ) ^ j β := by
    rw [Coordinates.GaussianGrid.scaledCoordinate, pow_add]
    field_simp
  refine le_of_mul_le_mul_right ?_ (pow_pos hp (j β))
  rw [e]
  exact_mod_cast l

omit [Fintype B] [DecidableEq B] in
private theorem scaledCoordinate_error (P : BoxParameters) {D s : ℕ} (hs : s ≤ p ^ D) {ω : PairSample B} {β : B} {h : ℕ}
    {d : B → ℕ} (e : GaussianModel.gridIndex (p := p) P D ω β = h)
    (l : h * p ^ j β ≤ d β + s ∧ d β ≤ h * p ^ j β + s) :
    |P.y ω β - Coordinates.GaussianGrid.scaledCoordinate p j D d β| ≤ 2 := by
  have hp : (1 : ℝ) ≤ p := Nat.one_le_cast.2 (Fact.out : p.Prime).pos
  have hq : (1 : ℝ) ≤ (p : ℝ) ^ D := one_le_pow₀ hp
  have hj : (0 : ℝ) < (p : ℝ) ^ j β := by positivity
  have hs' : (s : ℝ) ≤ (p : ℝ) ^ D := by exact_mod_cast hs
  have low : (h : ℝ) ≤ Coordinates.GaussianGrid.scaledCoordinate p j D d β * (p : ℝ) ^ D + s :=
    label_le_scaledCoordinate D (l.1.trans (Nat.add_le_add_left
      (Nat.le_mul_of_pos_right _ (pow_pos (Fact.out : p.Prime).pos _)) _))
  have high : Coordinates.GaussianGrid.scaledCoordinate p j D d β * (p : ℝ) ^ D ≤ h + (p : ℝ) ^ D := by
    have e : Coordinates.GaussianGrid.scaledCoordinate p j D d β * (p : ℝ) ^ D * (p : ℝ) ^ j β = d β := by
      rw [Coordinates.GaussianGrid.scaledCoordinate, pow_add]
      field_simp
    refine le_of_mul_le_mul_right ?_ hj
    rw [e]
    have : d β ≤ (h + p ^ D) * p ^ j β :=
      l.2.trans (add_mul h _ _ ▸ Nat.add_le_add_left
        (hs.trans (Nat.le_mul_of_pos_right _ (pow_pos (Fact.out : p.Prime).pos _))) _)
    exact_mod_cast this
  have := abs_lt.1 (label_rounding_error P D e)
  rw [abs_le]
  constructor <;> refine le_of_mul_le_mul_right ?_ (zero_lt_one.trans_le hq) <;>
    nlinarith [this.1, this.2]

namespace FiniteGridLift
variable {M : ValuedSpace.{0} (PrimeFieldClosure p)} {c s : ℕ} {w : CellGrid M j c} {η : ℝ} (g : FiniteGridLift w s η)

omit [Fintype B] in
private theorem lift_mono : Monotone g.lift := fun S S' h => by
  rw [← inf_eq_left, ← g.lift_inf, inf_eq_left.2 h]

omit [Fintype B] in
private theorem lift_bottom : g.lift ⊥ = ⊥ :=
  CompleteValuedLattice.eq_bot_of_val_nonpos (L := g.N.Sub Unit) (((g.length ⊥).2).trans_eq (by rw [dim_bot, mul_zero]))
end FiniteGridLift

private theorem length_trace_le_one (X : GaussianModel p Ω j κ) (P : BoxParameters) (S : Ω.Sub Unit) : subspaceLength (X.traceCell P S) ≤ 1 := by
  have top : subspaceLength (⊤ : Ω.Sub Unit) = 1 := by
    rw [← X.C.cellUniv, ← val_eq_dim, X.C.valCell _ .univ, X.law, probReal_univ]
  have h₁ : subspaceLength (S ⊓ X.M P) ≤ subspaceLength (⊤ : Ω.Sub Unit) := length_strictMono.monotone le_top
  have h₂ : 0 ≤ subspaceLength (S ⊓ X.liftBase P) := ENNReal.toReal_nonneg
  rw [InducedOperators.length_trace_unit]
  linarith

private theorem weightedSum_indicator_first (T : Finset B) (ω : PairSample B) : weightedSum (nonnegativeIndicator T) 0 ω = ∑ β ∈ T, (ω β).1 := by
  simp [weightedSum, nonnegativeIndicator, apply_ite ((↑) : ℝ≥0 → ℝ), ite_mul]

section Module
variable {X : GaussianModel p Ω j κ} {P : BoxParameters} {D c s : ℕ} {η : ℝ} {w : CellGrid (X.traceSpace P) j (c + 1)}
  (g : FiniteGridLift w s η)
  (hw : ∀ H : Set (B → ℕ),
    w.G.gridSpace H = X.traceCell P (X.C.cell {ω | ∃ h ∈ H, ∀ β, GaussianModel.gridIndex (p := p) P D ω β = h β}))

omit [Fintype B] [DecidableEq B] [Fact p.Prime] in
private theorem measurableSet_near [Finite B] (d : B → ℕ) :
    MeasurableSet (P.truncatedStrip ∩ {ω : PairSample B | ∀ β, |P.y ω β - Coordinates.GaussianGrid.scaledCoordinate p j D d β| ≤ 2}) := by
  have := Fintype.ofFinite B
  refine P.measurable_truncatedStrip.inter ?_
  rw [Set.ofPred_forall]
  exact .iInter fun β =>
    measurableSet_le (((measurable_pi_apply β).comp P.measurable_y).sub_const _).abs
      measurable_const

include hw

private theorem gridRange_le_trace {H : Set (B → ℕ)} {F : Set (PairSample B)} (hF : MeasurableSet F)
    (h : {ω | ∃ h ∈ H, ∀ β, GaussianModel.gridIndex (p := p) P D ω β = h β} ∩ P.truncatedStrip ⊆ F) :
    w.G.gridSpace H ≤ X.traceCell P (X.C.cell F) :=
  (hw H).trans_le (trace_le_on_strip X P (measurableSet_labels P D H) hF h)

private theorem block_le_lift_near (hs : s ≤ p ^ D) (d : B → ℕ) :
    g.a.G.gridSpace {d} ≤
      g.lift (X.traceCell P (X.C.cell
        (P.truncatedStrip ∩ {ω | ∀ β, |P.y ω β - Coordinates.GaussianGrid.scaledCoordinate p j D d β| ≤ 2}))) := by
  refine (g.le_lift d).trans (g.lift_mono (gridRange_le_trace hw (measurableSet_near d) ?_))
  rintro ω ⟨⟨h, hh, e⟩, hω⟩
  exact ⟨hω, fun β => scaledCoordinate_error P hs (e β) (hh β)⟩

private theorem lift_le_near_blocks (hs : s ≤ p ^ D) (E : Set (PairSample B)) (hE : MeasurableSet E) :
    g.lift (X.traceCell P (X.C.cell E)) ≤
      g.a.G.gridSpace {d | ∃ ω ∈ E ∩ P.truncatedStrip, ∀ β, |P.y ω β - Coordinates.GaussianGrid.scaledCoordinate p j D d β| ≤ 2} := by
  have cover : X.traceCell P (X.C.cell E) ≤
      w.G.gridSpace {h | ∃ ω ∈ E ∩ P.truncatedStrip, ∀ β, GaussianModel.gridIndex (p := p) P D ω β = h β} := by
    rw [hw]
    refine trace_le_on_strip X P hE (measurableSet_labels P D _) fun ω hω => ?_
    obtain ⟨h, e⟩ := exists_label_on_strip (p := p) P D hω.2
    exact ⟨h, ⟨ω, hω, e⟩, e⟩
  refine (g.lift_mono cover).trans ((g.lift_le _).trans (g.a.G.gridSpace_mono ?_))
  rintro d ⟨h, ⟨ω, hω, e⟩, hd⟩ -
  exact ⟨ω, hω, fun β => scaledCoordinate_error P hs (e β) (hd β)⟩

private theorem nonzero_block_bound (hs : s ≤ p ^ D) (d : B → ℕ) (hd : g.a.G.π d ≠ 0) (β : B) :
    Coordinates.GaussianGrid.scaledCoordinate p j D d β ≤ P.R + P.Δ + 2 := by
  by_contra! hβ
  have empty : P.truncatedStrip ∩ {ω : PairSample B | ∀ β, |P.y ω β - Coordinates.GaussianGrid.scaledCoordinate p j D d β| ≤ 2} = ∅ := by
    refine Set.eq_empty_of_forall_notMem fun ω ⟨hω, hNear⟩ => ?_
    have h₁ := (abs_le.1 (hNear β)).1
    have h₂ := (hω.1 β).1
    simp only [BoxParameters.y, pairSum] at h₁ h₂
    linarith [(hω.2 β).2]
  have := block_le_lift_near g hw hs d
  rw [empty, X.C.cell_empty, GaussianModel.traceCell, traceTo_bot, FiniteGridLift.lift_bottom, le_bot_iff, GridProjections.gridSpace,
    GridProjections.projectGrid_singleton, Endomorphisms.image_top_eq_bot_iff] at this
  exact hd this

private theorem move_threshold (u : Approximation X D c) (hs : s + 1 ≤ p ^ D) (hc : c ≤ p ^ D)
    (hU : ∀ ξ S, S ≤ X.M P → (X.traceCell P S).mapEnd (w.U ξ).1 = X.traceCell P (S.mapEnd (u.U ξ).1))
    (z : B → ℤ) (T : Finset B) (d : B → ℕ) (a : ℝ)
    (ha : a ≤ ∑ β ∈ T, (P.A + P.Δ - 3 - Coordinates.GaussianGrid.scaledCoordinate p j D d β)) :
    (g.a.G.gridSpace {d}).mapEnd (evaluateAction g.a.T (Coordinates.WittCoordinates.integerWittPoint p (PrimeFieldClosure p) z)) ≤
      g.lift (X.traceCell P (X.Y z (nonnegativeIndicator T) 0 a)) := by
  have hq : (0 : ℝ) < (p : ℝ) ^ D := pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) D
  have hs' : (s : ℝ) + 1 ≤ (p : ℝ) ^ D := by exact_mod_cast hs
  have hc' : (c : ℝ) ≤ (p : ℝ) ^ D := by exact_mod_cast hc
  rcases T.eq_empty_or_nonempty with rfl | hT
  · have : X.Y z (nonnegativeIndicator ∅) 0 a = ⊤ := by
      rw [X.fix z _ _ a fun β => by simp [nonnegativeIndicator], X.zero_eq_cell, ← X.C.cellUniv]
      exact congrArg _ (Set.eq_univ_of_forall fun ω => by simpa [weightedSum_indicator_first] using ha)
    rw [this, GaussianModel.traceCell, traceTo_top, g.lift_top]
    exact le_top
  have hM : MeasurableSet (P.outerRegion : Set (PairSample B)) := P.measurable_outerRegion
  have hL : MeasurableSet {ω : PairSample B | a + c / (p : ℝ) ^ D ≤ weightedSum (nonnegativeIndicator T) 0 ω} :=
    measurableSet_le measurable_const (measurable_weightedSum _ _)
  have cover : w.G.gridSpace {h | ∀ β, h β * p ^ j β ≤ d β + s} ≤
      X.traceCell P (X.M P ⊓ X.Y 0 (nonnegativeIndicator T) 0 (a + c / (p : ℝ) ^ D)) := by
    have cut : X.M P ⊓ X.Y 0 (nonnegativeIndicator T) 0 (a + c / (p : ℝ) ^ D) =
        X.C.cell (P.outerRegion ∩ {ω | a + c / (p : ℝ) ^ D ≤ weightedSum (nonnegativeIndicator T) 0 ω}) := by
      rw [X.zero_eq_cell]
      exact (X.C.cellInter _ _ hM hL).symm
    rw [cut]
    refine gridRange_le_trace hw (hM.inter hL) ?_
    rintro ω ⟨⟨h, hh, e⟩, hω⟩
    refine ⟨fun β => ⟨(hω.1 β).1, (hω.2 β).1⟩, ?_⟩
    have hz : ∀ β, P.A + P.Δ - 3 - Coordinates.GaussianGrid.scaledCoordinate p j D d β + 1 ≤ (ω β).1 := fun β => by
      have h₁ := (abs_lt.1 (label_rounding_error P D (e β))).2
      have h₂ : (h β : ℝ) ≤ Coordinates.GaussianGrid.scaledCoordinate p j D d β * (p : ℝ) ^ D + s :=
        label_le_scaledCoordinate D ((hh β).trans (Nat.add_le_add_left
          (Nat.le_mul_of_pos_right _ (pow_pos (Fact.out : p.Prime).pos _)) _))
      have h₃ : P.y ω β ≤ Coordinates.GaussianGrid.scaledCoordinate p j D d β + 1 :=
        le_of_mul_le_mul_right (by nlinarith) hq
      simp only [BoxParameters.y] at h₃
      linarith
    have sum := Finset.sum_le_sum fun β (_ : β ∈ T) => hz β
    have card : (1 : ℝ) ≤ T.card := Nat.one_le_cast.2 hT.card_pos
    have small : (c : ℝ) / (p : ℝ) ^ D ≤ 1 := (div_le_one hq).2 hc'
    rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one] at sum
    rw [Set.mem_ofPred_eq, weightedSum_indicator_first]
    linarith
  refine (g.move _ d).trans (g.lift_mono ((Endomorphisms.mapEnd_mono _ cover).trans ?_))
  rw [hU _ _ inf_le_left]
  refine (traceTo _ Unit).mono
    ((Endomorphisms.mapEnd_mono _ inf_le_right).trans ((u.pt z T _).trans_eq ?_))
  rw [add_sub_cancel_right]
end Module

theorem assembleApproximateLifts : ApproximateLiftReduction := by
  intro uniformScale trace p _ B _ _ j Ω κ X P c η hη
  obtain ⟨s, hs⟩ := uniformScale p B j (c + 1) η hη
  filter_upwards [eventually_ge_atTop (s + c + 1)] with D hD u
  have pow : D ≤ p ^ D := (Nat.lt_pow_self (Fact.out : p.Prime).one_lt).le
  have hs1 : s + 1 ≤ p ^ D := by omega
  have hs0 : s ≤ p ^ D := by omega
  have hc : c ≤ p ^ D := by omega
  obtain ⟨w, hw, hU⟩ := extractCellGrid u P
  obtain ⟨g⟩ := hs _ w
  have hGraded := trace p B j Ω κ X P D w.G hw
  exact ⟨{
    N := g.N
    a := g.a
    L := {
      lift S := g.lift (X.traceCell P S)
      mono := g.lift_mono.comp (traceTo (X.liftBase_le_ceiling P) Unit).mono
      lift_inf S S' h := by
        rw [← g.lift_inf, GaussianModel.traceCell, traceTo_inf _ ((Sub.pow_unit _).trans_le h)]
      lift_restrict S := congrArg g.lift (InducedOperators.trace_clip _ S)
      length S := by
        rw [← InducedOperators.length_trace_unit (X.liftBase_le_ceiling P)]
        have h₁ := g.length (X.traceCell P S)
        have h₂ := length_trace_le_one X P S
        have h₃ : 0 ≤ subspaceLength (X.traceCell P S) := ENNReal.toReal_nonneg
        constructor <;> nlinarith
      respects_grid S hS := g.respects_grid _ (hGraded S hS)
      top := nonzero_block_bound g hw hs0
      le_lift := block_le_lift_near g hw hs0
      lift_le := lift_le_near_blocks g hw hs0 }
    move := move_threshold g hw u hs1 hc hU }⟩

end PrimeGeometry.Estimates

end RationalAbcReading.LocalGeometry
