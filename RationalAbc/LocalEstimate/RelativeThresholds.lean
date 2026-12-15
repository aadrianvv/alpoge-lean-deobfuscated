import RationalAbc.LocalEstimate.RelativeCells

/-!
# The relative length lost by lifting a translated threshold

Project 11, P.M16142. Reading of Alpöge–Anonymous–Claude.
Translate the threshold while fixing the outer cell and the lift base.
A grid point within distance 3 in each coordinate meets the relaxed
threshold whenever the first-coordinate sum clears an extra 9 per
selected coordinate. The intervening slab costs at most 18b/(5σ)
for b coordinates. Lift errors add at most 3/(4σ).

The theorem takes the exact five premises of ThresholdBoundInput,
including the scale inequality. The proof uses the other four directly.
-/

noncomputable section
namespace RationalAbcReading.LocalGeometry
open MeasureTheory
open scoped NNReal BigOperators
namespace PrimeGeometry.Estimates
open LinearSystems LinearSystems.ValuedSpace LinearSystems.SubmoduleModel
open LinearSystems.Coordinates.GaussianGrid (PrimeFieldClosure PairSample GaussianModel BoxParameters weightedSum nonnegativeIndicator gaussianPairs pairSum slotLevel coordinatesOverSlots)
open LinearSystems.Coordinates.GaussianGrid.GaussianCells (FixedCell measurable_halfspace weightedSum_first
  weightedSum_single_second weightedSum_single_both cell_length sum_indicator)

section Sets
variable {B : Type}

private theorem outer_diff_strip (P : BoxParameters) : P.outerRegion \ P.truncatedStrip = P.outerRegion ∩
    ((⋃ β : B, {ω : PairSample B | P.A + P.Δ ≤ pairSum ω β}) ∪ ⋃ β : B, {ω : PairSample B | P.R ≤ (ω β).2}) := by
  ext ω
  simp only [BoxParameters.outerRegion, BoxParameters.truncatedStrip, BoxParameters.uncutStrip, Set.mem_sdiff, Set.mem_inter_iff, Set.mem_union,
    Set.mem_iUnion, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨hM, hg⟩
    refine ⟨hM, ?_⟩
    by_contra h
    push Not at h
    exact hg ⟨fun β => ⟨(hM β).1, h.1 β⟩, fun β => ⟨(hM β).2, h.2 β⟩⟩
  · rintro ⟨hM, h⟩
    refine ⟨hM, fun ⟨hStrip, hx⟩ => ?_⟩
    rcases h with ⟨β, hβ⟩ | ⟨β, hβ⟩
    · exact (not_le.2 (hStrip β).2) hβ
    · exact (not_le.2 (hx β).2) hβ

private theorem strip_subset_outer (P : BoxParameters) : (P.truncatedStrip : Set (PairSample B)) ⊆ P.outerRegion :=
  fun _ hω β => ⟨(hω.1 β).1, (hω.2 β).1⟩
end Sets

section Symmetry
variable {B : Type} [Fintype B] [DecidableEq B] {p : ℕ} [Fact p.Prime] {j : B → ℕ}
  {Ω : ValuedSpace.{0} (PrimeFieldClosure p)} {κ : ℝ}

private theorem translation_fixes_cells (X : GaussianModel p Ω j κ) (P : BoxParameters) (z : B → ℤ) :
    ∃ g : Ω.Sub Unit ≃o Ω.Sub Unit, (∀ S, subspaceLength (g S) = subspaceLength S) ∧
      (∀ s t c, g (X.Y 0 s t c) = X.Y z s t c) ∧ g (X.M P) = X.M P ∧ g (X.liftBase P) = X.liftBase P := by
  obtain ⟨g, len, hg⟩ := X.move z
  have level : ∀ s t c, s ≤ t → FixedCell X.C g {ω | c ≤ weightedSum s t ω} := fun s t c h =>
    ⟨measurable_halfspace s t c, by rw [← X.zero_eq_cell, hg, X.fix z s t c h]⟩
  have v : ∀ β c, FixedCell X.C g {ω | c ≤ pairSum ω β} := fun β c => by
    simpa only [weightedSum_single_both] using level (Pi.single β 1) (Pi.single β 1) c le_rfl
  have x : ∀ β c, FixedCell X.C g {ω : PairSample B | c ≤ (ω β).2} := fun β c => by
    simpa only [weightedSum_single_second] using level 0 (Pi.single β 1) c zero_le
  have M : FixedCell X.C g P.outerRegion := by
    have : P.outerRegion = ⋂ β : B, ({ω : PairSample B | P.A ≤ pairSum ω β} ∩ {ω | 0 ≤ (ω β).2}) := by
      ext ω
      simp [BoxParameters.outerRegion]
    rw [this]
    exact .iInter fun β => (v β P.A).inter (x β 0)
  have K : FixedCell X.C g (P.outerRegion \ P.truncatedStrip) := by
    rw [outer_diff_strip]
    exact M.inter ((FixedCell.iUnion fun β => v β _).union (FixedCell.iUnion fun β => x β _))
  exact ⟨g, len, hg, M.2, K.2⟩

private theorem cell_length_difference (X : GaussianModel p Ω j κ) (P : BoxParameters) {E : Set (PairSample B)}
    (hE : MeasurableSet E) :
    subspaceLength (X.C.cell E ⊓ X.M P) - subspaceLength (X.C.cell E ⊓ X.liftBase P) = (gaussianPairs j κ).real (E ∩ P.truncatedStrip) := by
  have hM := P.measurable_outerRegion (B := B)
  have hK := hM.diff (P.measurable_truncatedStrip (B := B))
  rw [GaussianModel.M, GaussianModel.liftBase, ← X.C.cellInter _ _ hE hM, ← X.C.cellInter _ _ hE hK,
    cell_length X (hE.inter hM), cell_length X (hE.inter hK), Set.inter_sdiff_distrib_left,
    measureReal_sdiff (Set.inter_subset_inter_right _ (strip_subset_outer P))
      (hE.inter P.measurable_truncatedStrip)]
  ring

private theorem translated_length_difference (X : GaussianModel p Ω j κ) (P : BoxParameters) (z : B → ℤ) (s t : B → ℝ≥0) (c : ℝ) :
    subspaceLength (X.Y z s t c ⊓ X.M P) - subspaceLength (X.Y z s t c ⊓ X.liftBase P) =
      (gaussianPairs j κ).real ({ω | c ≤ weightedSum s t ω} ∩ P.truncatedStrip) := by
  obtain ⟨g, len, hg, hM, hK⟩ := translation_fixes_cells X P z
  rw [← hg, ← hM, ← hK, ← g.map_inf, ← g.map_inf, len, len, X.zero_eq_cell]
  exact cell_length_difference X P (measurable_halfspace s t c)
end Symmetry

private theorem injective_of_unit {p : ℕ} [Fact p.Prime] {M : ValuedSpace.{0} (PrimeFieldClosure p)}
    {f : M.toSubmoduleModel.endomorphismAlgebra} (h : IsUnit f) : Function.Injective f.1 := by
  obtain ⟨u, rfl⟩ := h
  refine Function.LeftInverse.injective (g := (↑u⁻¹ : M.toSubmoduleModel.endomorphismAlgebra).1) fun x => ?_
  calc (↑u⁻¹ : M.toSubmoduleModel.endomorphismAlgebra).1 ((u : M.toSubmoduleModel.endomorphismAlgebra).1 x)
      = ((↑u⁻¹ * ↑u : M.toSubmoduleModel.endomorphismAlgebra)).1 x := rfl
    _ = x := by rw [u.inv_mul]; rfl

theorem liftThresholdBounds : ThresholdBoundInput := by
  intro _ shift len slabBound weightBounds p _ ι _ _ dep n a e σ S z T θ hT
  set b := Fintype.card (Coordinates.WittCoordinates.Coordinate dep)
  set P := boxParameters b n a e σ
  obtain ⟨hDiscarded, hBoundaryLe, -⟩ := weightBounds p ι dep n a e σ S
  have hKM : S.X.liftBase P ≤ S.X.M P := hDiscarded.trans hBoundaryLe
  have hσ : 0 < σ := by
    obtain ⟨hb1, hn1, ⟨he, -⟩, ⟨ha, -⟩, hl⟩ := S.sizes
    have hb' : (0 : ℝ) < b := by exact_mod_cast hb1
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn1
    exact lt_of_lt_of_le (div_pos (mul_pos (mul_pos (mul_pos (by norm_num) (pow_pos hb' 3)) hn')
      (by linarith)) (pow_pos he 2)) hl
  obtain ⟨π, hd⟩ := S.dist
  set f := S.Z.ϱ (S.E z)
  have inj : Function.Injective f.1 :=
    injective_of_unit ((shift p ι dep S.Z.toGradedWittAction).2 _ (hd.point_constant z))
  set U := coordinatesOverSlots dep T
  have hUne : U.Nonempty := by
    obtain ⟨l, hl⟩ := hT
    exact ⟨⟨(l, 0), (S.depth l).1⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, hl⟩⟩
  set c : ℝ := U.card * P.A - θ * P.N with hc
  set H : Set (Coordinates.WittCoordinates.Coordinate dep → ℕ) :=
    {t | ∑ β ∈ U, (coordinateWeight p t β - P.Δ + 6) ≤ θ * P.N}
  set Y := S.X.Y (fun β => z β.1.1) (nonnegativeIndicator U) 0 c
  have hQ : (S.Z.G.gridSpace H).mapEnd f ≤ S.Z.L.lift Y := by
    refine (Sub.gc_mapEnd_comapEnd f).l_le (S.Z.G.gridSpace_le fun t ht => (Sub.gc_mapEnd_comapEnd f).le_u ?_)
    refine S.Z.point z U t c ?_
    have split : ∑ β ∈ U, (P.A + P.Δ - 6 - coordinateWeight p t β) +
        ∑ β ∈ U, (coordinateWeight p t β - P.Δ + 6) = U.card * P.A := by
      rw [← Finset.sum_add_distrib, Finset.sum_congr rfl fun _ _ => by ring, Finset.sum_const,
        nsmul_eq_mul]
    have ht' : ∑ β ∈ U, (coordinateWeight p t β - P.Δ + 6) ≤ θ * P.N := ht
    linarith
  have hLiftAtom : S.Z.L.lift Y ≤ S.Z.L.lift (originalAtom S.X.toGaussianModel P (.t z T θ)) := by
    rw [← S.Z.L.lift_restrict Y]
    exact S.Z.L.mono (sup_le_sup (inf_comm _ _).le hDiscarded)
  simp only [PointedWittLift.liftedAtom, originalAtom]
  refine ⟨sup_le (hQ.trans hLiftAtom) (S.Z.L.mono le_sup_right), ?_⟩
  have two := ((len p _ (slotLevel dep) S.Ω S.Z.N (σ ^ 2) (1 / (4 * σ)) 3 S.X.toGaussianModel P S.Z.G (coordinateWeight p)
    S.Z.L (Y ⊓ S.X.M P ⊔ S.X.liftBase P) (S.X.boundarySpace P) (sup_le inf_le_right hKM)).1 le_sup_right hDiscarded hBoundaryLe).2
  have join : Y ⊓ S.X.M P ⊔ S.X.liftBase P ⊔ S.X.boundarySpace P = S.X.M P ⊓ Y ⊔ S.X.boundarySpace P := by
    rw [sup_assoc, sup_eq_right.2 hDiscarded, inf_comm]
  rw [join, S.Z.L.lift_restrict] at two
  have hUpper := (S.Z.L.length Y).2
  have hLength := translated_length_difference S.X.toGaussianModel P (fun β => z β.1.1) (nonnegativeIndicator U) 0 c
  set E' := {ω : PairSample (Coordinates.WittCoordinates.Coordinate dep) | c + 9 * U.card ≤ weightedSum (nonnegativeIndicator U) 0 ω}
  have mE' : MeasurableSet E' := measurable_halfspace _ _ _
  have hLower := (S.Z.L.length (S.X.C.cell E')).1
  have hDeepLength := cell_length_difference S.X.toGaussianModel P mE'
  have hIndicator : ∀ ω : PairSample (Coordinates.WittCoordinates.Coordinate dep), weightedSum (nonnegativeIndicator U) 0 ω = ∑ β ∈ U, (ω β).1 :=
    fun ω => by rw [weightedSum_first, sum_indicator]
  have hsub : S.Z.L.lift (S.X.C.cell E') ≤ S.Z.G.gridSpace H := by
    refine (S.Z.L.lift_le E' mE').trans (S.Z.G.gridSpace_mono fun t ht _ => ?_)
    obtain ⟨ω, ⟨hω, -⟩, hNear⟩ := ht
    have hDeep : c + 9 * U.card ≤ ∑ β ∈ U, (ω β).1 := by rw [← hIndicator]; exact hω
    have hCoord : ∀ β ∈ U, coordinateWeight p t β - P.Δ + 6 ≤ P.A + 9 - (ω β).1 := fun β _ => by
      have := (abs_le.1 (hNear β)).1
      simp only [BoxParameters.y] at this
      linarith
    have total := Finset.sum_le_sum hCoord
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul] at total
    change ∑ β ∈ U, (coordinateWeight p t β - P.Δ + 6) ≤ θ * P.N
    linarith
  have hImageLength : subspaceLength ((S.Z.G.gridSpace H).mapEnd f) = subspaceLength (S.Z.G.gridSpace H) :=
    Endomorphisms.length_mapEnd_of_injective inj _
  have hMono := length_mono hsub
  have hSlab := slabBound _ (slotLevel dep) σ c (9 * U.card) U hσ (by positivity) hUne
  have cover : {ω | c ≤ weightedSum (nonnegativeIndicator U) 0 ω} ∩ P.truncatedStrip ⊆ (E' ∩ P.truncatedStrip) ∪
      {ω | c ≤ ∑ β ∈ U, (ω β).1 ∧ ∑ β ∈ U, (ω β).1 ≤ c + 9 * U.card} := by
    rintro ω ⟨hω, hg⟩
    by_cases deep : c + 9 * U.card ≤ weightedSum (nonnegativeIndicator U) 0 ω
    · exact .inl ⟨deep, hg⟩
    · have hLevel : c ≤ weightedSum (nonnegativeIndicator U) 0 ω := hω
      rw [hIndicator] at hLevel deep
      exact .inr ⟨hLevel, (not_le.1 deep).le⟩
  have mass := (measureReal_mono (μ := gaussianPairs (slotLevel dep) (σ ^ 2)) cover (measure_ne_top _ _)).trans
    (measureReal_union_le _ _)
  have hTriangle := ValuedLattice.rel_triangle (S.Z.L.lift (S.X.M P ⊓ Y ⊔ S.X.boundarySpace P))
    (S.Z.L.lift Y ⊔ S.Z.L.lift (S.X.boundarySpace P)) ((S.Z.G.gridSpace H).mapEnd f ⊔ S.Z.L.lift (S.X.boundarySpace P))
  have sup := ValuedLattice.rel_sup_le (S.Z.L.lift Y) ((S.Z.G.gridSpace H).mapEnd f) (S.Z.L.lift (S.X.boundarySpace P))
  have hDiff : ValuedLattice.rel (S.Z.L.lift Y) ((S.Z.G.gridSpace H).mapEnd f) =
      subspaceLength (S.Z.L.lift Y) - subspaceLength ((S.Z.G.gridSpace H).mapEnd f) := by
    rw [ValuedLattice.rel, inf_eq_right.2 hQ]
    rfl
  have card : (U.card : ℝ) ≤ b := Nat.cast_le.2 (Finset.card_le_univ U)
  have bound : 2 / 5 * (9 * U.card) / σ + 3 * (1 / (4 * σ)) ≤ (18 / 5 * b + 3 / 4) / σ := by
    rw [show 2 / 5 * (9 * (U.card : ℝ)) / σ + 3 * (1 / (4 * σ)) = (18 / 5 * U.card + 3 / 4) / σ by
      field_simp; ring]
    exact div_le_div_of_nonneg_right (by linarith) hσ.le
  linarith

end PrimeGeometry.Estimates

end RationalAbcReading.LocalGeometry
