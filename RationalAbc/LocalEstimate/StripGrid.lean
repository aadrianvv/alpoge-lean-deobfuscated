import RationalAbc.LocalEstimate.ForwardGrid
import RationalAbc.LocalEstimate.TraceGrid
import RationalAbc.LocalEstimate.FlatBoxes
import Mathlib.MeasureTheory.Order.Group.Lattice

/-!
# Lifting a Gaussian strip to a graded grid

P.M17319, continuing TraceModel and TraceGrid. Given an approximation
of defect c, the trace on the strip gives a cell grid of defect c + 1.
Choose a forward lift for that defect. Its width s is independent of D,
so eventually both s and c + 2 are at most p^D.

A floor difference approximates the reflected coordinate times p^D
with error less than one. The forward lift then moves its scaled label
by at most one. These two estimates give the window of radius two in
both grid inclusions. The label bound on a nonzero projection follows
by observing that a window above R + Δ + 2 misses the strip.

The trace has length at most one. Hence the multiplicative overhead
η of the forward lift costs at most η in absolute length. The theorem
uses η = ε² r Δ^(card B) and states an implication for all sufficiently
large D. It does not construct the initial approximation. The good-box
hypothesis uses FlatBoxes with the seven parameter fields in source order.
-/

noncomputable section
namespace RationalAbcReading.LocalGeometry

-- Project 11 · P.M17319 · lines 11–17, 343–529
open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
namespace LinearSystems.Coordinates.GaussianGrid
open ValuedSpace SubmoduleModel

variable {B : Type} [Fintype B] [DecidableEq B] {p : ℕ} [Fact p.Prime] {j : B → ℕ} {Ω : ValuedSpace.{0} (PrimeFieldClosure p)} {κ : ℝ}
omit [Fintype B] [DecidableEq B] [Fact p.Prime] in
private theorem gridIndex_error (P : BoxParameters) (D : ℕ) {ω : PairSample B} {β : B} {h : ℕ} (e : GaussianModel.gridIndex (p := p) P D ω β = h) :
    |P.y ω β * (p : ℝ) ^ D - h| < 1 := by
  have e' : ((⌊(P.A + P.Δ) * (p : ℝ) ^ D⌋ : ℝ) - ⌊(ω β).1 * (p : ℝ) ^ D⌋) = h := by
    simpa only [GaussianModel.gridIndex, Int.cast_sub, Int.cast_natCast] using congrArg ((↑) : ℤ → ℝ) e
  rw [← e', BoxParameters.y, sub_mul, abs_lt]
  constructor <;> linarith [Int.floor_le ((P.A + P.Δ) * (p : ℝ) ^ D), Int.lt_floor_add_one ((P.A + P.Δ) * (p : ℝ) ^ D),
    Int.floor_le ((ω β).1 * (p : ℝ) ^ D), Int.lt_floor_add_one ((ω β).1 * (p : ℝ) ^ D)]

omit [Fintype B] [DecidableEq B] in
private theorem le_scaledCoordinate_mul_add (D : ℕ) {d : B → ℕ} {β : B} {h c : ℕ} (l : h * p ^ j β ≤ d β + c * p ^ j β) :
    (h : ℝ) ≤ scaledCoordinate p j D d β * (p : ℝ) ^ D + c := by
  have hp : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
  have e : (scaledCoordinate p j D d β * (p : ℝ) ^ D + c) * (p : ℝ) ^ j β = d β + c * (p : ℝ) ^ j β := by
    rw [scaledCoordinate, pow_add]
    field_simp
  refine le_of_mul_le_mul_right ?_ (pow_pos hp (j β))
  rw [e]
  exact_mod_cast l

omit [Fintype B] [DecidableEq B] in
private theorem reflected_coordinate_error (P : BoxParameters) {D s : ℕ} (hs : s ≤ p ^ D) {ω : PairSample B} {β : B} {h : ℕ} {d : B → ℕ}
    (e : GaussianModel.gridIndex (p := p) P D ω β = h) (l : h * p ^ j β ≤ d β ∧ d β ≤ h * p ^ j β + s) :
    |P.y ω β - scaledCoordinate p j D d β| ≤ 2 := by
  have hp : (1 : ℝ) ≤ p := Nat.one_le_cast.2 (Fact.out : p.Prime).pos
  have hq : (1 : ℝ) ≤ (p : ℝ) ^ D := one_le_pow₀ hp
  have hj : (0 : ℝ) < (p : ℝ) ^ j β := by positivity
  have low : (h : ℝ) ≤ scaledCoordinate p j D d β * (p : ℝ) ^ D := by
    simpa using le_scaledCoordinate_mul_add (j := j) (c := 0) D (l.1.trans (Nat.le_add_right _ _))
  have high : scaledCoordinate p j D d β * (p : ℝ) ^ D ≤ h + (p : ℝ) ^ D := by
    have e : scaledCoordinate p j D d β * (p : ℝ) ^ D * (p : ℝ) ^ j β = d β := by
      rw [scaledCoordinate, pow_add]
      field_simp
    refine le_of_mul_le_mul_right ?_ hj
    rw [e]
    have : d β ≤ (h + p ^ D) * p ^ j β :=
      l.2.trans (add_mul h _ _ ▸ Nat.add_le_add_left
        (hs.trans (Nat.le_mul_of_pos_right _ (pow_pos (Fact.out : p.Prime).pos _))) _)
    exact_mod_cast this
  have := abs_lt.1 (gridIndex_error P D e)
  rw [abs_le]
  constructor <;> refine le_of_mul_le_mul_right ?_ (zero_lt_one.trans_le hq) <;> nlinarith [this.1, this.2]

namespace ForwardGridLift
variable {M : ValuedSpace.{0} (PrimeFieldClosure p)} {c s : ℕ} {w : CellGrid M j c} {η : ℝ} (g : ForwardGridLift w s η)
omit [Fintype B] in
private theorem lift_mono : Monotone g.lift := fun S S' h => by
  rw [← inf_eq_left, ← g.lift_inf, inf_eq_left.2 h]

omit [Fintype B] in
private theorem lift_bot : g.lift ⊥ = ⊥ :=
  CompleteValuedLattice.eq_bot_of_val_nonpos (L := g.N.Sub Unit) ((g.length_upper ⊥).trans_eq (by rw [dim_bot, mul_zero]))
end ForwardGridLift

private theorem GaussianModel.length_traceCell_le_one (X : GaussianModel p Ω j κ) (P : BoxParameters) (S : Ω.Sub Unit) : subspaceLength (X.traceCell P S) ≤ 1 := by
  have top : subspaceLength (⊤ : Ω.Sub Unit) = 1 := by
    rw [← X.C.cellUniv, ← val_eq_dim, X.C.valCell _ .univ, X.law, probReal_univ]
  have h₁ : subspaceLength (S ⊓ X.M P) ≤ subspaceLength (⊤ : Ω.Sub Unit) := length_strictMono.monotone le_top
  have h₂ : 0 ≤ subspaceLength (S ⊓ X.liftBase P) := ENNReal.toReal_nonneg
  rw [InducedOperators.length_trace_unit]
  linarith

private theorem weightedSum_indicator_first (T : Finset B) (ω : PairSample B) : weightedSum (nonnegativeIndicator T) 0 ω = ∑ β ∈ T, (ω β).1 := by
  simp [weightedSum, nonnegativeIndicator, apply_ite ((↑) : ℝ≥0 → ℝ), ite_mul]

section Mod
variable {X : GaussianModel p Ω j κ} {P : BoxParameters} {D c s : ℕ} {η : ℝ} {w : CellGrid (X.traceSpace P) j (c + 1)} (g : ForwardGridLift w s η)
  (hw : ∀ H : Set (B → ℕ),
    w.G.gridSpace H = X.traceCell P (X.C.cell {ω | ∃ h ∈ H, ∀ β, GaussianModel.gridIndex (p := p) P D ω β = h β}))

omit [DecidableEq B] [Fact p.Prime] in
private theorem measurable_label_window (d : B → ℕ) :
    MeasurableSet (P.truncatedStrip ∩ {ω : PairSample B | ∀ β, |P.y ω β - scaledCoordinate p j D d β| ≤ 2}) := by
  refine P.measurable_truncatedStrip.inter ?_
  rw [Set.ofPred_forall]
  exact .iInter fun β =>
    measurableSet_le (((measurable_pi_apply β).comp P.measurable_y).sub_const _).abs measurable_const

include hw
private theorem gridSpace_le_trace {H : Set (B → ℕ)} {F : Set (PairSample B)} (hF : MeasurableSet F)
    (h : GaussianModel.region p P D H ∩ P.truncatedStrip ⊆ F) : w.G.gridSpace H ≤ X.traceCell P (X.C.cell F) :=
  (hw H).trans_le (X.traceCell_mono_on_strip P (GaussianModel.measurable_region P D H) hF h)

private theorem le_lift (hs : s ≤ p ^ D) (d : B → ℕ) :
    g.a.G.gridSpace {d} ≤ g.lift (X.traceCell P (X.C.cell (P.truncatedStrip ∩ {ω | ∀ β, |P.y ω β - scaledCoordinate p j D d β| ≤ 2}))) := by
  refine (g.le_lift d).trans (g.lift_mono (gridSpace_le_trace hw (measurable_label_window d) ?_))
  rintro ω ⟨⟨h, hh, e⟩, hω⟩
  exact ⟨hω, fun β => reflected_coordinate_error P hs (e β) (hh β)⟩

private theorem lift_le (hs : s ≤ p ^ D) (E : Set (PairSample B)) (hE : MeasurableSet E) : g.lift (X.traceCell P (X.C.cell E)) ≤
    g.a.G.gridSpace {d | ∃ ω ∈ E ∩ P.truncatedStrip, ∀ β, |P.y ω β - scaledCoordinate p j D d β| ≤ 2} := by
  have cover : X.traceCell P (X.C.cell E) ≤ w.G.gridSpace {h | ∃ ω ∈ E ∩ P.truncatedStrip, ∀ β, GaussianModel.gridIndex (p := p) P D ω β = h β} := by
    rw [hw]
    refine X.traceCell_mono_on_strip P hE (GaussianModel.measurable_region (B := B) P D _) fun ω hω => ?_
    obtain ⟨h, -, e⟩ := GaussianModel.strip_subset_box (p := p) P D hω.2
    exact ⟨h, ⟨ω, hω, e⟩, e⟩
  refine (g.lift_mono cover).trans ((g.lift_le _).trans (g.a.G.gridSpace_mono ?_))
  rintro d ⟨h, ⟨ω, hω, e⟩, hd⟩ -
  exact ⟨ω, hω, fun β => reflected_coordinate_error P hs (e β) (hd β)⟩

private theorem label_upper (hs : s ≤ p ^ D) (d : B → ℕ) (hd : g.a.G.π d ≠ 0) (β : B) : scaledCoordinate p j D d β ≤ P.R + P.Δ + 2 := by
  by_contra! hβ
  have empty : P.truncatedStrip ∩ {ω : PairSample B | ∀ β, |P.y ω β - scaledCoordinate p j D d β| ≤ 2} = ∅ := by
    refine Set.eq_empty_of_forall_notMem fun ω ⟨hω, hWindow⟩ => ?_
    have h₁ := (abs_le.1 (hWindow β)).1
    have h₂ := (hω.1 β).1
    simp only [BoxParameters.y, pairSum] at h₁ h₂
    linarith [(hω.2 β).2]
  have := le_lift g hw hs d
  rw [empty, X.C.cell_empty, GaussianModel.traceCell, traceTo_bot, g.lift_bot, le_bot_iff, GridProjections.gridSpace, GridProjections.projectGrid_singleton,
    Endomorphisms.image_top_eq_bot_iff] at this
  exact hd this

private theorem move_integer (u : Approximation X D c) (hc : c + 2 ≤ p ^ D)
    (hU : ∀ ξ S, S ≤ X.M P → (X.traceCell P S).mapEnd (w.U ξ).1 = X.traceCell P (S.mapEnd (u.U ξ).1))
    (z : B → ℤ) (T : Finset B) (d : B → ℕ) (a : ℝ) (ha : a ≤ ∑ β ∈ T, (P.A + P.Δ - 3 - scaledCoordinate p j D d β)) :
    (g.a.G.gridSpace {d}).mapEnd (evaluateAction g.a.T (WittCoordinates.integerWittPoint p (PrimeFieldClosure p) z)) ≤ g.lift (X.traceCell P (X.Y z (nonnegativeIndicator T) 0 a)) := by
  have hq : (0 : ℝ) < (p : ℝ) ^ D := pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) D
  have hc' : (c : ℝ) + 2 ≤ (p : ℝ) ^ D := by exact_mod_cast hc
  rcases T.eq_empty_or_nonempty with rfl | hT
  · have : X.Y z (nonnegativeIndicator ∅) 0 a = ⊤ := by
      rw [X.fix z _ _ a fun β => by simp [nonnegativeIndicator], X.zero_eq_cell, ← X.C.cellUniv]
      exact congrArg _ (Set.eq_univ_of_forall fun ω => by simpa [weightedSum_indicator_first] using ha)
    rw [this, GaussianModel.traceCell, traceTo_top, g.lift_top]
    exact le_top
  have hM : MeasurableSet (P.outerRegion : Set (PairSample B)) := P.measurable_outerRegion
  have hL : MeasurableSet {ω : PairSample B | a + c / (p : ℝ) ^ D ≤ weightedSum (nonnegativeIndicator T) 0 ω} :=
    measurableSet_le measurable_const (measurable_weightedSum _ _)
  have cover : w.G.gridSpace {h | ∀ β, h β * p ^ j β ≤ d β + (c + 1) * p ^ j β} ≤
      X.traceCell P (X.M P ⊓ X.Y 0 (nonnegativeIndicator T) 0 (a + c / (p : ℝ) ^ D)) := by
    have cut : X.M P ⊓ X.Y 0 (nonnegativeIndicator T) 0 (a + c / (p : ℝ) ^ D) =
        X.C.cell (P.outerRegion ∩ {ω | a + c / (p : ℝ) ^ D ≤ weightedSum (nonnegativeIndicator T) 0 ω}) := by
      rw [X.zero_eq_cell]
      exact (X.C.cellInter _ _ hM hL).symm
    rw [cut]
    refine gridSpace_le_trace hw (hM.inter hL) ?_
    rintro ω ⟨⟨h, hh, e⟩, hω⟩
    refine ⟨fun β => ⟨(hω.1 β).1, (hω.2 β).1⟩, ?_⟩
    have hz : ∀ β, P.A + P.Δ - 3 - scaledCoordinate p j D d β + 1 ≤ (ω β).1 := fun β => by
      have h₁ := (abs_lt.1 (gridIndex_error P D (e β))).2
      have h₂ := le_scaledCoordinate_mul_add (j := j) D (hh β)
      have h₃ : P.y ω β ≤ scaledCoordinate p j D d β + 1 := le_of_mul_le_mul_right (by push_cast at h₂; nlinarith) hq
      simp only [BoxParameters.y] at h₃
      linarith
    have sum := Finset.sum_le_sum fun β (_ : β ∈ T) => hz β
    have card : (1 : ℝ) ≤ T.card := Nat.one_le_cast.2 hT.card_pos
    have small : (c : ℝ) / (p : ℝ) ^ D ≤ 1 := (div_le_one hq).2 (by linarith)
    rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one] at sum
    rw [Set.mem_ofPred_eq, weightedSum_indicator_first]
    linarith
  refine (g.move _ d).trans (g.lift_mono ((Endomorphisms.mapEnd_mono _ cover).trans ?_))
  rw [hU _ _ inf_le_left]
  refine (traceTo _ Unit).mono ((Endomorphisms.mapEnd_mono _ inf_le_right).trans ((u.pt z T _).trans_eq ?_))
  rw [add_sub_cancel_right]
end Mod

theorem eventually_nonempty_stripGridLift (X : GaussianModel p Ω j κ) {P : BoxParameters} (hP : RationalAbcReading.LocalEstimate.BoxParameters.IsGood ⟨P.A, P.N, P.Δ, P.R, P.ε, P.r, P.s⟩ j κ) (c : ℕ) :
    ∀ᶠ D in atTop, Nonempty (Approximation X D c) → Nonempty (StripGridLift X P D) := by
  have hε : 0 < P.ε := hP.ε_pos
  have hεΔ : 8 ≤ P.ε * P.Δ := hP.width_lower
  have hΔ : 0 < P.Δ := (mul_pos_iff_of_pos_left hε).1 (by linarith [hεΔ])
  have hη : 0 < P.ε ^ 2 * (P.r * P.Δ ^ Fintype.card B) := by
    have hr : 0 < P.r := hP.r_pos
    positivity
  obtain ⟨s, hs⟩ := exists_forwardGridLift (p := p) j (c + 1) hη
  filter_upwards [eventually_ge_atTop s, eventually_ge_atTop (c + 2)] with D hWidth hDefect ⟨u⟩
  have pow : D ≤ p ^ D := (Nat.lt_pow_self (Fact.out : p.Prime).one_lt).le
  obtain ⟨w, hw, hU⟩ := extractCellGrid u P
  obtain ⟨g⟩ := hs _ w
  exact ⟨{
    N := g.N
    a := g.a
    lift S := g.lift (X.traceCell P S)
    mono := g.lift_mono.comp (traceTo (X.liftBase_le_ceiling P) Unit).mono
    lift_inf S S' h := by rw [← g.lift_inf, GaussianModel.traceCell, traceTo_inf _ ((Sub.pow_unit _).trans_le h)]
    lift_restrict S := congrArg g.lift (InducedOperators.trace_clip _ S)
    lift_top := by rw [GaussianModel.traceCell, traceTo_top, g.lift_top]
    length_lower S := (InducedOperators.length_trace_unit _ S).ge.trans (g.length_lower _)
    length_upper S := by
      rw [← InducedOperators.length_trace_unit (X.liftBase_le_ceiling P)]
      refine (g.length_upper _).trans ?_
      nlinarith [X.length_traceCell_le_one P S]
    top := label_upper g hw (hWidth.trans pow)
    le_lift := le_lift g hw (hWidth.trans pow)
    lift_le := lift_le g hw (hWidth.trans pow)
    move := move_integer g hw u (hDefect.trans pow) hU }⟩

end LinearSystems.Coordinates.GaussianGrid

end RationalAbcReading.LocalGeometry
end
