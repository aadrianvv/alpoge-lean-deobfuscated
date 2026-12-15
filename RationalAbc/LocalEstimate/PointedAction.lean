import RationalAbc.LocalEstimate.PointedLiftInput
import RationalAbc.LocalEstimate.PointedShifts

/-!
# From a Witt operator lift to a pointed grid action

Project 11, P.M72799. Reading of Alpöge–Anonymous–Claude.
First group the fine projection labels by division by p^D. The coordinate
size bound forces the coefficients of large shifts to vanish. This is
the cutoff required by the operator lifting theorem. A second bound,
on the total shift, removes the correction in the point condition.

The final theorem takes the full P.M91836 lifting statement as an
explicit hypothesis. All the preceding grid and support calculations
are independent of that existence result.
-/

noncomputable section

namespace RationalAbcReading.LocalGeometry

-- The exact input proved in P.M91836:11–17, still a hypothesis here.
namespace LinearSystems.Coordinates.WittCoordinates

abbrev WittOperatorLiftInput : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (K : Type) [Field K]
    [CharP K p] [Infinite K], ∃ π e, WittDualityData p dep K π e ∧ ∀ (E : Type) [Ring E] [Algebra K E] (D : ℕ)
      (t : WittMultiIndex (coordinateDepth dep) →₀ E), OperatorRepresentation p K t → (∀ I (β : Coordinate dep), p ^ (D + β.1.2 + 1) ≤ slotDegree p I β → t I = 0) →
      ∃ ϱ ν, OperatorLift p K D t e ϱ ν

end LinearSystems.Coordinates.WittCoordinates

open MeasureTheory
open scoped BigOperators
namespace PrimeGeometry.Estimates
open LinearSystems LinearSystems.ValuedSpace LinearSystems.SubmoduleModel
open LinearSystems.Coordinates.GaussianGrid (PrimeFieldClosure PairSample nonnegativeIndicator GridProjections GradedAction GaussianModel BoxParameters evaluateAction slotLevel)
open LinearSystems.Coordinates.GaussianGrid.ShiftLemmas (project_empty project_mul_of_mapsTo project_mul_of_disjoint
  zero_of_zero_blocks image_le_of_mapsTo mapsToSubmodule commute_of_degree_span dualWeight_eq_of_indicators)
open LinearSystems.Coordinates.WittCoordinates (WittMultiIndex Coordinate CoordPolynomial integerWittPoint dualIndexWeight levelMoment indicatorWeight OperatorLift operatorDegreeSpan scaledDegreeSpan slotDegree operatorValue)

-- P.M72799:16–103. Group d by its quotient under division by p^D.
-- Adding p^D times s shifts the new label by precisely s.
section Coarsening
variable {K : Type} [Field K] {N : ValuedSpace.{0} K} {B : Type}

private def coarseLabel (p D : ℕ) (d : B → ℕ) : B → ℕ := fun β => d β / p ^ D

private theorem coarseLabel_add {p : ℕ} (hp : 0 < p) (D : ℕ) (d s : B → ℕ) :
    coarseLabel p D (d + p ^ D • s) = coarseLabel p D d + s :=
  funext fun β => by
    simp only [coarseLabel, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact Nat.add_mul_div_left _ _ (pow_pos hp D)

open Classical in
private theorem sum_coarse_projections (p : ℕ) (G : GridProjections N (B → ℕ)) (D : ℕ) (H : Set (B → ℕ)) :
    ((Finsupp.mapDomain (coarseLabel p D) G.π).sum fun t f => if t ∈ H then f else 0) =
      G.projectGrid (coarseLabel p D ⁻¹' H) := by
  rw [Finsupp.sum_mapDomain_index (h := fun t f => if t ∈ H then f else 0) (fun _ => by simp)
    fun _ _ _ => by split_ifs <;> simp]
  rfl

open Classical in
private theorem sum_at_singleton {α M : Type} [AddCommMonoid M] (v : α →₀ M) (a : α) :
    (v.sum fun i f => if i ∈ ({a} : Set α) then f else 0) = v a := by
  rw [Finsupp.sum, Finset.sum_eq_single a]
  · simp
  · exact fun j _ hj => by simp [hj]
  · exact fun ha => by simp [Finsupp.notMem_support_iff.1 ha]

private theorem mapDomain_eq_project (p : ℕ) (G : GridProjections N (B → ℕ)) (D : ℕ) (t : B → ℕ) :
    Finsupp.mapDomain (coarseLabel p D) G.π t = G.projectGrid (coarseLabel p D ⁻¹' {t}) := by
  rw [← sum_coarse_projections]
  classical
  convert (sum_at_singleton _ t).symm

private def coarseGrading (p : ℕ) (G : GridProjections N (B → ℕ)) (D : ℕ) : GridProjections N (B → ℕ) where
  π := Finsupp.mapDomain (coarseLabel p D) G.π
  idem t := by rw [mapDomain_eq_project, G.projectGrid_mul, Set.inter_self]
  orthogonal t t' h := by
    rw [mapDomain_eq_project, mapDomain_eq_project, G.projectGrid_mul, ← Set.preimage_inter,
      (Set.singleton_inter_eq_empty (a := t) (s := {t'})).2 (by simpa using h), Set.preimage_empty,
      project_empty]
  total := by
    rw [Finsupp.sum_mapDomain_index (fun _ => rfl) fun _ _ _ => rfl]
    exact G.total

private theorem coarse_projection (p : ℕ) (G : GridProjections N (B → ℕ)) (D : ℕ) (t : B → ℕ) :
    (coarseGrading p G D).π t = G.projectGrid (coarseLabel p D ⁻¹' {t}) :=
  mapDomain_eq_project p G D t

private theorem coarse_range (p : ℕ) (G : GridProjections N (B → ℕ)) (D : ℕ) (H : Set (B → ℕ)) :
    (coarseGrading p G D).gridSpace H = G.gridSpace (coarseLabel p D ⁻¹' H) := by
  change Sub.mapEnd ((coarseGrading p G D).projectGrid H) ⊤ = Sub.mapEnd (G.projectGrid _) ⊤
  rw [← sum_coarse_projections]
  rfl

private theorem stable_under_projection {ι : Type} {G : GridProjections N ι} {S : N.Sub Unit} (h : G.IsGridStable S)
    (s : Set ι) : S.mapEnd (G.projectGrid s) ≤ S := by
  classical
  unfold GridProjections.projectGrid Finsupp.sum
  refine Finset.sum_induction _ (fun f => S.mapEnd f ≤ S)
    (fun f g hf hg => (Sub.mapEnd_add_le f g S).trans (sup_le hf hg))
    ((Sub.mapEnd_zero S).trans_le bot_le)
    fun i _ => ?_
  dsimp only
  split_ifs
  · exact h i
  · exact (Sub.mapEnd_zero S).trans_le bot_le

private theorem graded_coarse {p D : ℕ} {G : GridProjections N (B → ℕ)} {S : N.Sub Unit} (h : G.IsGridStable S) :
    (coarseGrading p G D).IsGridStable S :=
  fun t => by rw [coarse_projection]; exact stable_under_projection h _

private theorem coarse_shift {p : ℕ} (hp : 0 < p) {G : GridProjections N (B → ℕ)} {D : ℕ} {f : N.toSubmoduleModel.endomorphismAlgebra}
    {s : B → ℕ} (h : ∀ d, f * G.π d = G.π (d + p ^ D • s) * f) (t : B → ℕ) :
    f * (coarseGrading p G D).π t = (coarseGrading p G D).π (t + s) * f := by
  rw [coarse_projection, coarse_projection]
  set A := coarseLabel p D ⁻¹' {t}
  have mem : ∀ d, d + p ^ D • s ∈ coarseLabel p D ⁻¹' {t + s} ↔ d ∈ A := fun d => by
    simp only [A, Set.mem_preimage, Set.mem_singleton_iff, coarseLabel_add hp]
    exact add_left_inj s
  have split : G.projectGrid A + G.projectGrid Aᶜ = 1 := by
    rw [← G.projectGrid_union disjoint_compl_right, Set.union_compl_self, G.projectGrid_univ]
  calc f * G.projectGrid A = G.projectGrid (coarseLabel p D ⁻¹' {t + s}) * f * G.projectGrid A :=
        (project_mul_of_mapsTo G h fun d hd => (mem d).2 hd).symm
    _ = G.projectGrid (coarseLabel p D ⁻¹' {t + s}) * f * (G.projectGrid A + G.projectGrid Aᶜ) := by
        rw [mul_add, project_mul_of_disjoint (s := Aᶜ) G h
          fun d (hd : d ∈ Aᶜ) hd' => hd ((mem d).1 hd'), add_zero]
    _ = _ := by rw [split, mul_one]
end Coarsening

section Action
variable {p : ℕ} [Fact p.Prime] {ι : Type} [Finite ι] [DecidableEq ι] {dep : ι → ℕ}

omit [Finite ι] [DecidableEq ι] in
private theorem coarse_coordinate_bounds (D : ℕ) (d : Coordinate dep → ℕ) (β : Coordinate dep) :
    coordinateWeight p (coarseLabel p D d) β ≤ Coordinates.GaussianGrid.scaledCoordinate p (slotLevel dep) D d β ∧
      Coordinates.GaussianGrid.scaledCoordinate p (slotLevel dep) D d β ≤ coordinateWeight p (coarseLabel p D d) β + 1 := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  have hq : (0 : ℝ) < (p : ℝ) ^ D := pow_pos (Nat.cast_pos.2 hp) D
  have hk : (1 : ℝ) ≤ (p : ℝ) ^ β.1.2 := one_le_pow₀ (by exact_mod_cast hp)
  have hPowPos : (0 : ℝ) < (p : ℝ) ^ β.1.2 := by linarith
  have e : Coordinates.GaussianGrid.scaledCoordinate p (slotLevel dep) D d β = d β / (p : ℝ) ^ D / (p : ℝ) ^ β.1.2 := by
    rw [Coordinates.GaussianGrid.scaledCoordinate, div_div, ← pow_add]
  have lo : ((d β / p ^ D : ℕ) : ℝ) ≤ d β / (p : ℝ) ^ D := by
    rw [le_div_iff₀ hq]; exact_mod_cast Nat.div_mul_le_self (d β) (p ^ D)
  have up : d β ≤ (d β / p ^ D + 1) * p ^ D := by
    rw [add_mul, one_mul]; exact (Nat.lt_div_mul_add (pow_pos hp D)).le
  have hi : (d β : ℝ) / (p : ℝ) ^ D ≤ (d β / p ^ D : ℕ) + 1 := by
    rw [div_le_iff₀ hq]; exact_mod_cast up
  have one : 1 / (p : ℝ) ^ β.1.2 ≤ 1 := (div_le_one hPowPos).2 hk
  simp only [coordinateWeight, coarseLabel]
  rw [e]
  refine ⟨div_le_div_of_nonneg_right lo hPowPos.le, ?_⟩
  calc (d β : ℝ) / (p : ℝ) ^ D / (p : ℝ) ^ β.1.2
        ≤ (((d β / p ^ D : ℕ) : ℝ) + 1) / (p : ℝ) ^ β.1.2 :=
        div_le_div_of_nonneg_right hi hPowPos.le
    _ = ((d β / p ^ D : ℕ) : ℝ) / (p : ℝ) ^ β.1.2 + 1 / (p : ℝ) ^ β.1.2 := add_div _ _ _
    _ ≤ _ := by linarith

omit [Finite ι] [DecidableEq ι] in
private theorem coarse_radius {D : ℕ} {d : Coordinate dep → ℕ} {β : Coordinate dep} {y r : ℝ}
    (h : |y - Coordinates.GaussianGrid.scaledCoordinate p (slotLevel dep) D d β| ≤ r) :
    |y - coordinateWeight p (coarseLabel p D d) β| ≤ r + 1 := by
  obtain ⟨h₁, h₂⟩ := coarse_coordinate_bounds (p := p) D d β
  rw [abs_le] at h ⊢
  constructor <;> linarith [h.1, h.2]

omit [Finite ι] [DecidableEq ι] in
private theorem scaledCoordinate_add_le {D : ℕ} {d w : Coordinate dep → ℕ} {β : Coordinate dep}
    (hw : w β ≤ 2 * p ^ (D + β.1.2)) :
    Coordinates.GaussianGrid.scaledCoordinate p (slotLevel dep) D (d + w) β ≤
      Coordinates.GaussianGrid.scaledCoordinate p (slotLevel dep) D d β + 2 := by
  have hq : (0 : ℝ) < (p : ℝ) ^ (D + β.1.2) := pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) _
  have h : (w β : ℝ) / (p : ℝ) ^ (D + β.1.2) ≤ 2 := by
    rw [div_le_iff₀ hq]; exact_mod_cast hw
  have e : Coordinates.GaussianGrid.scaledCoordinate p (slotLevel dep) D (d + w) β =
      Coordinates.GaussianGrid.scaledCoordinate p (slotLevel dep) D d β + (w β : ℝ) / (p : ℝ) ^ (D + β.1.2) := by
    simp only [Coordinates.GaussianGrid.scaledCoordinate, Pi.add_apply, Nat.cast_add, add_div]
  linarith

omit [DecidableEq ι] in
private theorem measurableSet_cellNeighborhood (P : BoxParameters) (a : Coordinate dep → ℝ) (r : ℝ) :
    MeasurableSet {ω : PairSample (Coordinate dep) | ∀ β, |P.y ω β - a β| ≤ r} := by
  rw [Set.ofPred_forall]
  exact MeasurableSet.iInter fun β => measurableSet_le
    ((((measurable_pi_apply β).comp P.measurable_y).sub_const _).abs) measurable_const

variable {N : ValuedSpace.{0} (PrimeFieldClosure p)}

omit [Finite ι] in
private theorem shiftSpan_mono {E : Type} [Ring E] [Algebra (PrimeFieldClosure p) E] {C : Coordinate dep → ℕ}
    {t : WittMultiIndex C →₀ E} {Q Q' : (Coordinate dep → ℕ) → Prop} (h : ∀ w, Q w → Q' w) :
    operatorDegreeSpan p (PrimeFieldClosure p) t Q ≤ operatorDegreeSpan p (PrimeFieldClosure p) t Q' :=
  Submodule.span_mono fun _ ⟨I, hI, e⟩ => ⟨I, h _ hI, e⟩

omit [Finite ι] in
private theorem homogeneous_shift (a : GradedAction N (slotLevel dep)) {D : ℕ} {s : WittMultiIndex dep} {f : N.toSubmoduleModel.endomorphismAlgebra}
    (h : f ∈ scaledDegreeSpan p (PrimeFieldClosure p) D a.T s) (d : Coordinate dep → ℕ) :
    f * a.G.π d = a.G.π (d + p ^ D • ⇑s) * f := by
  induction h using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨I, hI, rfl⟩ := hx
    rw [← show slotDegree p I = p ^ D • (s : Coordinate dep → ℕ) from funext hI]
    exact a.homogeneous I d
  | zero => rw [zero_mul, mul_zero]
  | add x y _ _ hx hy => rw [add_mul, mul_add, hx, hy]
  | smul c x _ hx => rw [smul_mul_assoc, mul_smul_comm, hx]

omit [Finite ι] in
private theorem image_le_shifted_range (a : GradedAction N (slotLevel dep)) {Q : (Coordinate dep → ℕ) → Prop}
    {f : N.toSubmoduleModel.endomorphismAlgebra} (h : f ∈ operatorDegreeSpan p (PrimeFieldClosure p) a.T Q) (H : Set (Coordinate dep → ℕ)) :
    (a.G.gridSpace H).mapEnd f ≤ a.G.gridSpace {d | ∃ d' ∈ H, ∃ w, Q w ∧ d = d' + w} := by
  refine (Submodule.span_le (p := mapsToSubmodule _ _)).2 ?_ h
  rintro _ ⟨I, hI, rfl⟩
  exact image_le_of_mapsTo _ (a.homogeneous I) fun d hd => ⟨d, hd, _, hI, rfl⟩

omit [Finite ι] in
private theorem zero_of_missing_targets (a : GradedAction N (slotLevel dep)) {Q : (Coordinate dep → ℕ) → Prop}
    (hQ : ∀ d w, Q w → a.G.π (d + w) = 0) {f : N.toSubmoduleModel.endomorphismAlgebra} (h : f ∈ operatorDegreeSpan p (PrimeFieldClosure p) a.T Q) :
    f = 0 := by
  refine (Submodule.mem_bot (PrimeFieldClosure p)).1 ((Submodule.span_le (p := ⊥)).2 ?_ h)
  rintro _ ⟨I, hI, rfl⟩
  exact (Submodule.mem_bot (PrimeFieldClosure p)).2
    (zero_of_zero_blocks a.G fun d => by rw [a.homogeneous, hQ d _ hI, zero_mul])

variable {Ω : ValuedSpace.{0} (PrimeFieldClosure p)} {κ : ℝ} {X : GaussianModel p Ω (slotLevel dep) κ} {P : BoxParameters} {D : ℕ} {η : ℝ}

private theorem zero_of_large_coordinate (g : ApproximateAction X P D η) (hp : P.R + P.Δ + 2 < p)
    (I : WittMultiIndex (LinearSystems.Coordinates.GaussianGrid.slotDepth (slotLevel dep))) (β : Coordinate dep)
    (hI : p ^ (D + β.1.2 + 1) ≤ slotDegree p I β) :
    g.a.T I = 0 := by
  have hp0 : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
  refine zero_of_zero_blocks g.a.G fun d => ?_
  have zero : g.a.G.π (d + slotDegree p I) = 0 := by
    by_contra hActive
    have top := g.L.top _ hActive β
    have low : (p : ℝ) ^ (D + β.1.2 + 1) ≤ ((d + slotDegree p I) β : ℕ) := by
      exact_mod_cast hI.trans (Nat.le_add_left _ _)
    rw [Coordinates.GaussianGrid.scaledCoordinate, div_le_iff₀ (pow_pos hp0 _)] at top
    rw [pow_succ'] at low
    have := le_of_mul_le_mul_right (low.trans top) (pow_pos hp0 _)
    linarith
  rw [g.a.homogeneous, zero, zero_mul]

private theorem zero_of_large_total (g : ApproximateAction X P D η)
    (hp : Fintype.card (Coordinate dep) * (P.R + P.Δ + 2) < p) {f : g.N.toSubmoduleModel.endomorphismAlgebra}
    (h : f ∈ operatorDegreeSpan p (PrimeFieldClosure p) g.a.T fun w => (p : ℝ) ≤ ∑ β, (w β : ℝ) / (p : ℝ) ^ (D + β.1.2)) :
    f = 0 := by
  refine zero_of_missing_targets g.a (fun d w hw => ?_) h
  by_contra hActive
  have up : ∑ β, Coordinates.GaussianGrid.scaledCoordinate p (slotLevel dep) D (d + w) β ≤
      Fintype.card (Coordinate dep) * (P.R + P.Δ + 2) := by
    calc ∑ β, Coordinates.GaussianGrid.scaledCoordinate p (slotLevel dep) D (d + w) β ≤ ∑ _β : Coordinate dep, (P.R + P.Δ + 2) :=
          Finset.sum_le_sum fun β _ => g.L.top _ hActive β
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have low : ∑ β, (w β : ℝ) / (p : ℝ) ^ (D + β.1.2) ≤
      ∑ β, Coordinates.GaussianGrid.scaledCoordinate p (slotLevel dep) D (d + w) β :=
    Finset.sum_le_sum fun β _ => div_le_div_of_nonneg_right
      (by exact_mod_cast Nat.le_add_left (w β) (d β)) (by positivity)
  linarith

-- P.M72799:236–263. The quotient map adds at most one unit of error.
-- Keep the same lift of subspaces and use the radius 3 on coarse labels.
private def coarseLift (g : ApproximateAction X P D η) :
    ApproximateLift X P η (coarseGrading p g.a.G D) (coordinateWeight p) 3 where
  lift := g.L.lift
  mono := g.L.mono
  lift_inf := g.L.lift_inf
  lift_restrict := g.L.lift_restrict
  length := g.L.length
  respects_grid S h := graded_coarse (g.L.respects_grid S h)
  top t ht β := by
    classical
    obtain ⟨d, hd, rfl⟩ :=
      Finset.mem_image.1 (Finsupp.mapDomain_support (Finsupp.mem_support_iff.2 ht))
    have h := g.L.top d (Finsupp.mem_support_iff.1 hd) β
    linarith [(coarse_coordinate_bounds (p := p) D d β).1]
  le_lift t := by
    rw [coarse_range]
    refine g.a.G.gridSpace_le fun d hd => (g.L.le_lift d).trans (g.L.mono (X.C.cell_mono_ae
      (P.measurable_truncatedStrip.inter (measurableSet_cellNeighborhood P _ _))
      (P.measurable_truncatedStrip.inter (measurableSet_cellNeighborhood P _ _)) (LE.le.eventuallySubset ?_)))
    rintro ω ⟨hg, hy⟩
    refine ⟨hg, fun β => ?_⟩
    have e : coarseLabel p D d = t := hd
    rw [← e]
    linarith [coarse_radius (p := p) (hy β)]
  lift_le E hE := by
    rw [coarse_range]
    refine (g.L.lift_le E hE).trans (g.a.G.gridSpace_mono fun d ⟨ω, hω, hy⟩ _ => ⟨ω, hω, fun β => ?_⟩)
    linarith [coarse_radius (p := p) (hy β)]

private theorem move_after_short_shift (g : ApproximateAction X P D η) (z : Coordinate dep → ℤ) (T : Finset (Coordinate dep))
    {J : g.N.toSubmoduleModel.endomorphismAlgebra}
    (hShort : J ∈ operatorDegreeSpan p (PrimeFieldClosure p) g.a.T fun w => ∀ β ∈ T, w β ≤ 2 * p ^ (D + β.1.2))
    (t : Coordinate dep → ℕ) (c : ℝ) (hc : c ≤ ∑ β ∈ T, (P.A + P.Δ - 6 - coordinateWeight p t β)) :
    ((coarseGrading p g.a.G D).gridSpace {t}).mapEnd (evaluateAction g.a.T (integerWittPoint p (PrimeFieldClosure p) z) * J) ≤
      g.L.lift (X.Y z (nonnegativeIndicator T) 0 c) := by
  rw [coarse_range, Sub.mapEnd_mul]
  refine ((Sub.gc_mapEnd_comapEnd _).monotone_l (image_le_shifted_range g.a hShort _)).trans
    (g.a.G.mapEnd_gridSpace_le fun d' ⟨d, hd, w, hw, hd'⟩ => ?_)
  subst hd'
  refine g.move z T (d + w) c (hc.trans (Finset.sum_le_sum fun β hβ => ?_))
  have e : coarseLabel p D d = t := hd
  have h₁ := scaledCoordinate_add_le (p := p) (d := d) (hw β hβ)
  have h₂ := (coarse_coordinate_bounds (p := p) D d β).2
  rw [← e]
  linarith

private theorem weight_eq_sum {C : Type} (w : C → ℝ) (a : C →₀ ℕ) :
    Finsupp.weight w a = ∑ γ ∈ a.support, (a γ : ℝ) * w γ := by
  simp [Finsupp.weight_apply, Finsupp.sum, nsmul_eq_mul]

-- P.M72799:286–353. Singleton weights localize the support to one
-- slot. The strict moment increase excludes all lower or equal levels.
private theorem support_at_higher_levels {β : Coordinate dep} {s : WittMultiIndex dep}
    (hDual : ∀ l, dualIndexWeight p (indicatorWeight {l}) s = dualIndexWeight p (indicatorWeight {l}) (Finsupp.single β 1))
    (hHigher : levelMoment p (Finsupp.single β 1) < levelMoment p s) :
    (∀ β' ∈ s.support, β'.1.1 = β.1.1 ∧ β.1.2 < β'.1.2) ∧ dualIndexWeight p 1 s = 1 / (p : ℝ) ^ β.1.2 := by
  have hp : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have pos : ∀ k : ℕ, (0 : ℝ) < (p : ℝ) ^ k := fun k => pow_pos (by linarith) k
  have single : ∀ w : Coordinate dep → ℝ, Finsupp.weight w (Finsupp.single β 1) = w β := fun w => by
    simp [Finsupp.weight_apply]
  have ind : ∀ (l l' : ι), 0 ≤ indicatorWeight {l} l' := fun l l' => by
    simp only [indicatorWeight]; split_ifs <;> norm_num
  have deg : ∀ l, ∑ γ ∈ s.support, (s γ : ℝ) * (indicatorWeight {l} γ.1.1 / (p : ℝ) ^ γ.1.2) =
      indicatorWeight {l} β.1.1 / (p : ℝ) ^ β.1.2 := fun l => by
    have h := hDual l
    rwa [dualIndexWeight, dualIndexWeight, single, weight_eq_sum] at h
  have height : (β.1.2 : ℝ) / (p : ℝ) ^ β.1.2 <
      ∑ γ ∈ s.support, (s γ : ℝ) * (γ.1.2 / (p : ℝ) ^ γ.1.2) := by
    rwa [levelMoment, levelMoment, single, weight_eq_sum] at hHigher
  have one : ∀ γ ∈ s.support, (1 : ℝ) ≤ s γ := fun γ hγ => by
    exact_mod_cast Nat.one_le_iff_ne_zero.2 (Finsupp.mem_support_iff.1 hγ)
  have hSameSlot : ∀ γ ∈ s.support, γ.1.1 = β.1.1 := by
    intro γ hγ
    by_contra hDifferentSlot
    have h := deg γ.1.1
    have zero : indicatorWeight {γ.1.1} β.1.1 = 0 := by simp [indicatorWeight, Ne.symm hDifferentSlot]
    have le := Finset.single_le_sum
      (f := fun γ' => (s γ' : ℝ) * (indicatorWeight {γ.1.1} γ'.1.1 / (p : ℝ) ^ γ'.1.2))
      (fun γ' _ => mul_nonneg (Nat.cast_nonneg _) (div_nonneg (ind _ _) (pos _).le)) hγ
    have hpos : 0 < (s γ : ℝ) * (indicatorWeight {γ.1.1} γ.1.1 / (p : ℝ) ^ γ.1.2) := by
      simp only [indicatorWeight, Finset.mem_singleton, ↓reduceIte]
      exact mul_pos (by linarith [one γ hγ]) (div_pos one_pos (pos _))
    rw [zero, zero_div] at h
    linarith
  refine ⟨fun γ hγ => ⟨hSameSlot γ hγ, ?_⟩, ?_⟩
  · by_contra hk
    rw [not_lt] at hk
    set f : Coordinate dep → ℝ := fun γ' => (s γ' : ℝ) / (p : ℝ) ^ γ'.1.2 with hf
    have nonneg : ∀ γ', 0 ≤ f γ' := fun γ' => div_nonneg (Nat.cast_nonneg _) (pos _).le
    have total : ∑ γ' ∈ s.support, f γ' = 1 / (p : ℝ) ^ β.1.2 := by
      have e : ∀ γ' ∈ s.support,
          (s γ' : ℝ) * (indicatorWeight {β.1.1} γ'.1.1 / (p : ℝ) ^ γ'.1.2) = f γ' := by
        intro γ' h'
        have one' : indicatorWeight {β.1.1} γ'.1.1 = 1 := by simp [indicatorWeight, hSameSlot γ' h']
        rw [one']
        simp only [hf]
        ring
      have eβ : indicatorWeight {β.1.1} β.1.1 = 1 := by simp [indicatorWeight]
      rw [← Finset.sum_congr rfl e, deg, eβ]
    have hWeightLower : 1 / (p : ℝ) ^ β.1.2 ≤ f γ :=
      (one_div_le_one_div_of_le (pos _) (pow_le_pow_right₀ hp.le hk)).trans
        (div_le_div_of_nonneg_right (one γ hγ) (pos _).le)
    have split := Finset.add_sum_erase s.support f hγ
    have zero : ∀ γ' ∈ s.support.erase γ, f γ' = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun γ' _ => nonneg γ').1
        (le_antisymm (by linarith) (Finset.sum_nonneg fun γ' _ => nonneg γ'))
    have hWeightEq : f γ = 1 / (p : ℝ) ^ β.1.2 := by
      rw [Finset.sum_eq_zero zero, add_zero] at split; linarith
    have hsum : ∑ γ' ∈ s.support, (s γ' : ℝ) * (γ'.1.2 / (p : ℝ) ^ γ'.1.2) = γ.1.2 * f γ := by
      rw [← Finset.add_sum_erase _ _ hγ, Finset.sum_eq_zero fun γ' h' => ?_, add_zero]
      · simp only [hf]; ring
      · calc (s γ' : ℝ) * (γ'.1.2 / (p : ℝ) ^ γ'.1.2) = γ'.1.2 * f γ' := by simp only [hf]; ring
          _ = 0 := by rw [zero γ' h', mul_zero]
    rw [hsum, hWeightEq, mul_one_div] at height
    have : (γ.1.2 : ℝ) ≤ β.1.2 := by exact_mod_cast hk
    exact absurd height (not_lt.2 (div_le_div_of_nonneg_right this (pos _).le))
  · have := Fintype.ofFinite ι
    rw [dualWeight_eq_of_indicators hDual 1, dualIndexWeight, single]
    simp

omit [Finite ι] in
private theorem generator_remainder [Fintype ι] {E : Type} [Ring E] [Algebra (PrimeFieldClosure p) E]
    {T : WittMultiIndex (LinearSystems.Coordinates.WittCoordinates.coordinateDepth dep) →₀ E} {e : (ι → ℤ) → CoordPolynomial (PrimeFieldClosure p) dep}
    {ϱ : CoordPolynomial (PrimeFieldClosure p) dep →ₐ[PrimeFieldClosure p] E} {ν : Coordinate dep → E} (hl : OperatorLift p (PrimeFieldClosure p) D T e ϱ ν) (β : Coordinate dep) :
    ∃ r : WittMultiIndex dep →₀ E, ϱ (MvPolynomial.X β) = ν β + (r.sum fun _ f => f) ∧
      ∀ s, r s ∈ scaledDegreeSpan p (PrimeFieldClosure p) D T s ∧ (s ∈ r.support →
        (∀ l, dualIndexWeight p (indicatorWeight {l}) s = dualIndexWeight p (indicatorWeight {l}) (Finsupp.single β 1)) ∧
          levelMoment p (Finsupp.single β 1) < levelMoment p s) := by
  classical
  have h := hl.lead (Finsupp.single β 1) Finset.univ.toList (Finset.nodup_toList _)
    fun β' => Finset.mem_toList.2 (Finset.mem_univ β')
  have prod :
      (Finset.univ.toList.map fun β' => ν β' ^ (Finsupp.single β 1 : WittMultiIndex dep) β').prod = ν β := by
    rw [List.prod_map_eq_pow_single β _ fun β' hOther _ => by simp [Ne.symm hOther],
      List.count_eq_one_of_mem (Finset.nodup_toList _) (Finset.mem_toList.2 (Finset.mem_univ β)),
      pow_one, Finsupp.single_eq_same, pow_one]
  rw [prod, ← MvPolynomial.X] at h
  obtain ⟨r, hr, hsum⟩ := (Submodule.mem_iSup_iff_exists_finsupp _ _).1 h
  refine ⟨r, by rw [hsum]; abel, fun s => ⟨SetLike.le_def.1 (iSup_le fun _ => le_rfl) (hr s),
    fun hs => ?_⟩⟩
  by_contra hForbidden
  exact Finsupp.mem_support_iff.1 hs
    ((Submodule.mem_bot (PrimeFieldClosure p)).1 (SetLike.le_def.1 (iSup_le fun h => (hForbidden h).elim) (hr s)))

omit [Finite ι] in
private theorem indicator_singleton (β : Coordinate dep) : nonnegativeIndicator {β} = Pi.single β 1 :=
  funext fun γ => by by_cases h : γ = β <;> simp [nonnegativeIndicator, h]

end Action

-- P.M72799:384–417. The lifting theorem supplies a single choice
-- of π and e before the approximate action or ambient algebra is fixed.
theorem constructCellRepresentation
    (lifting : LinearSystems.Coordinates.WittCoordinates.WittOperatorLiftInput) :
    PointedLiftInput := by
  intro p _ ι _ _ dep
  obtain ⟨π, e, hd, hl⟩ := lifting p dep (PrimeFieldClosure p)
  refine ⟨π, e, hd, fun Ω κ X P D η hR hp g => ?_⟩
  have cut : ∀ β : Coordinate dep, P.R + P.Δ + 2 < p := fun β => by
    have : (1 : ℝ) ≤ Fintype.card (Coordinate dep) := by exact_mod_cast Fintype.card_pos_iff.2 ⟨β⟩
    nlinarith
  obtain ⟨ϱ, ν, hlift⟩ := hl g.N.toSubmoduleModel.endomorphismAlgebra D g.a.T g.a.rep fun I β hI =>
    zero_of_large_coordinate g (cut β) I β hI
  choose r hr using generator_remainder hlift
  have hp0 : 0 < p := (Fact.out : p.Prime).pos
  refine ⟨{ N := g.N, G := coarseGrading p g.a.G D, ϱ := ϱ, ν := ν, r := r
            generator := fun β => (hr β).1
            generator_step := fun β t => by
              rw [← Finsupp.single_eq_pi_single]
              exact coarse_shift hp0 (homogeneous_shift g.a (hlift.generator_mem β)) t
            remainder_step := fun β s t => coarse_shift hp0 (homogeneous_shift g.a ((hr β).2 s).1) t
            remainder_support := fun β s hs => support_at_higher_levels (((hr β).2 s).2 hs).1 (((hr β).2 s).2 hs).2
            commute := fun β β' s s' =>
              ⟨commute_of_degree_span g.a.rep (hlift.generator_mem β) (hlift.generator_mem β'),
                commute_of_degree_span g.a.rep (hlift.generator_mem β) ((hr β').2 s').1,
                commute_of_degree_span g.a.rep ((hr β).2 s).1 ((hr β').2 s').1⟩
            L := coarseLift g
            point := fun z T t c hc => ?_
            last := fun β => ?_ }⟩
  · obtain ⟨J, hShort, hCorrection⟩ := hlift.point z
    rw [sub_eq_zero.1 (zero_of_large_total g hp hCorrection)]
    exact move_after_short_shift g _ T (shiftSpan_mono (fun w hw β _ => hw β) hShort) t c hc
  · obtain ⟨J, hShort, f, hConst, hf⟩ := hlift.top β
    refine ⟨f, hConst, fun t c hc => ?_⟩
    rw [← hf, ← indicator_singleton β]
    refine move_after_short_shift g _ {β} (shiftSpan_mono (fun w hw β' hβ' => ?_) hShort) t c ?_
    · rw [Finset.mem_singleton.1 hβ']; exact hw.1
    · rw [Finset.sum_singleton]; exact hc

end PrimeGeometry.Estimates

end RationalAbcReading.LocalGeometry
