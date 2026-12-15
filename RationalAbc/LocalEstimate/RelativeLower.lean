import RationalAbc.LocalEstimate.RelativeModel

/-!
# A lower bound from surviving box mass

Project 11, P.M68730. Reading of Alpöge–Anonymous–Claude.
Restrict the grid space to the box with coordinate weights in
[Δ + 3, 2Δ + 3). Intersect it with the inverse image of the lifted
word. Low-weight vanishing lets us bound the intersection’s length
by the length of the kernel inside the box. Beyond the per-leaf
charge, one extra 5b/σ covers the box loss 3b/(2σ) and the lift
error 1/(4σ), with b the number of retained Witt coordinates.

The theorem assumes the nine inputs of LowerBoundInput. It uses no
shift calculation directly.
-/

noncomputable section
namespace RationalAbcReading.LocalGeometry
open scoped BigOperators
namespace PrimeGeometry.Estimates
open LinearSystems LinearSystems.ValuedSpace LinearSystems.SubmoduleModel
open LinearSystems.Coordinates.WittCoordinates (WittMultiIndex Coordinate dualIndexWeight)
open LinearSystems.Coordinates.GaussianGrid (leafCount coordinatesOverSlots)

section Images
variable {K : Type} [Field K] {M : ValuedSpace.{0} K}

private theorem image_inf_le_image_preimage (f : M.toSubmoduleModel.endomorphismAlgebra) (B C : M.Sub Unit) :
    B.mapEnd f ⊓ C ≤ (B ⊓ Sub.comapEnd f C).mapEnd f := by
  rintro y ⟨⟨x, hx, rfl⟩, hy⟩
  exact ⟨x, ⟨hx, hy⟩, rfl⟩

private theorem length_sub_preimage_le_relative (f : M.toSubmoduleModel.endomorphismAlgebra) (B C : M.Sub Unit) :
    subspaceLength B - subspaceLength (B ⊓ Sub.comapEnd f C) ≤ ValuedLattice.rel (B.mapEnd f) C := by
  have hSameKernel : B ⊓ Sub.comapEnd f C ⊓ Sub.comapEnd f ⊥ = B ⊓ Sub.comapEnd f ⊥ := by
    rw [inf_assoc, inf_eq_right.2 ((Sub.gc_mapEnd_comapEnd f).monotone_u bot_le)]
  have hB := dim_eq_endo_add_ker f B
  have hU := dim_eq_endo_add_ker f (B ⊓ Sub.comapEnd f C)
  have hImageLe := length_strictMono.monotone (image_inf_le_image_preimage f B C)
  rw [hSameKernel] at hU
  rw [ValuedLattice.rel, val_eq_dim, val_eq_dim]
  linarith

end Images

theorem lowerRelativeBound : LowerBoundInput := by
  intro scale _ len weightBounds res thresholdBounds word kernel vanish p _ ι _ _ dep n a e σ S z T x K hT hx hK hConstraint
  set P := boxParameters (Fintype.card (Coordinate dep)) n a e σ
  obtain ⟨hΔ, hN, heN, hScale, -⟩ := scale _ n a e σ P S.sizes rfl
  have hb : (1 : ℝ) ≤ Fintype.card (Coordinate dep) := by exact_mod_cast S.sizes.blocks
  have he := S.sizes.tolerance
  have hNpos : 0 < P.N := by linarith
  have hσ : 0 < σ := by linarith
  have hSlack : 3 * (Fintype.card (Coordinate dep) : ℝ) ≤ 2 * Fintype.card (Coordinate dep) * P.Δ := by nlinarith
  have hSmall : e * P.N ≤ P.N / 4 := by nlinarith
  set Z := S.Z
  set H : Set (Coordinate dep → ℕ) :=
    {t | ∀ β, P.Δ + 3 ≤ coordinateWeight p t β ∧ coordinateWeight p t β < 2 * P.Δ + 3}
  set f := Z.ϱ (S.E z)
  set C := K.eval Z.liftedAtom
  set U := Z.G.gridSpace H ⊓ Sub.comapEnd f C
  have hsum : ∀ t ∈ H, ∑ β, coordinateWeight p t β ≤ Fintype.card (Coordinate dep) * (2 * P.Δ + 3) :=
      fun t ht => by
    have := Finset.sum_le_card_nsmul Finset.univ (coordinateWeight p t) (2 * P.Δ + 3)
      fun β _ => (ht β).2.le
    rwa [Finset.card_univ, nsmul_eq_mul] at this
  obtain ⟨ρ⟩ := res p ι dep Z.toGradedWittAction ⌈P.N⌉₊
  have hLowGrid : U ≤ Z.G.gridSpace {t | weightedCoordinateSum p 1 t ≤ 2 * e * P.N} :=
    inf_le_left.trans (Z.G.gridSpace_mono fun t ht _ => by
      have := hsum t ht
      simp only [Set.mem_ofPred_eq, weightedCoordinateSum, Pi.one_apply, one_mul]
      linarith)
  have hVanish := vanish p ι dep n a e σ S ρ z K U hK hConstraint hLowGrid ((Sub.gc_mapEnd_comapEnd f _ _).2 inf_le_right)
  have hShort := ρ.short H U (fun t ht β => by
      have := Nat.le_ceil P.N
      linarith [(ht β).2]) inf_le_left fun t ht => hVanish _ (by
      rw [Coordinates.GaussianGrid.DualWeights.dualWeight_one]
      have := hsum t ht
      change ∑ β, coordinateWeight p t β < _
      linarith)
  have hSurviving : gaussianMassConstant dep n a e - 3 / 2 * (Fintype.card (Coordinate dep) : ℝ) / σ ≤
      subspaceLength (Z.G.gridSpace H) - subspaceLength (Z.G.gridSpace H ⊓ Z.kernel ⌈P.N⌉₊) := kernel p ι dep n a e σ S
  have hImageLe : (Z.G.gridSpace H).mapEnd f ≤ Z.L.lift (originalAtom S.X.toGaussianModel P (.t z T x)) := by
    refine le_trans ?_ (thresholdBounds p ι dep n a e σ S z T x hT).1
    refine le_sup_of_le_left (Endomorphisms.mapEnd_mono f (Z.G.gridSpace_mono fun t ht _ => ?_))
    have hcard : ((coordinatesOverSlots dep T).card : ℝ) ≤ Fintype.card (Coordinate dep) := by
      exact_mod_cast Finset.card_le_univ _
    have hle := Finset.sum_le_card_nsmul (coordinatesOverSlots dep T)
      (fun β => coordinateWeight p t β - P.Δ + 6) (P.Δ + 9) fun β _ => by linarith [(ht β).2]
    rw [nsmul_eq_mul] at hle
    have hThreshold : e * P.N ≤ x * P.N := mul_le_mul_of_nonneg_right hx hNpos.le
    have : ((coordinatesOverSlots dep T).card : ℝ) * (P.Δ + 9) ≤
        Fintype.card (Coordinate dep) * (P.Δ + 9) := mul_le_mul_of_nonneg_right hcard (by linarith)
    change ∑ β ∈ coordinatesOverSlots dep T, (coordinateWeight p t β - P.Δ + 6) ≤ x * P.N
    nlinarith
  obtain ⟨hK0, hBoundaryLe, -⟩ := weightBounds p ι dep n a e σ S
  obtain ⟨⟨hTailWord, hKM⟩, -, hWord⟩ := word p ι dep n a e σ S K hK
  have hTargetOuter : originalAtom S.X.toGaussianModel P (.t z T x) ≤ S.X.M P := sup_le inf_le_left hBoundaryLe
  have hlift := (len p (Coordinate dep) _ S.Ω Z.N _ _ _ S.X.toGaussianModel P Z.G _ Z.L _ _ hTargetOuter).1
    (hK0.trans le_sup_right) (hK0.trans hTailWord) hKM
  have hrel : subspaceLength (Z.G.gridSpace H) - subspaceLength U ≤ ValuedLattice.rel ((Z.G.gridSpace H).mapEnd f) C :=
    length_sub_preimage_le_relative f (Z.G.gridSpace H) C
  have hWordLoss : ValuedLattice.rel (Z.L.lift (K.eval (originalAtom S.X.toGaussianModel P))) C ≤
      (leafCount K : ℝ) * (5 * (Fintype.card (Coordinate dep) : ℝ) / σ) := hWord
  have hmono := ValuedLattice.rel_mono_left hImageLe C
  have hTriangle := ValuedLattice.rel_triangle (Z.L.lift (originalAtom S.X.toGaussianModel P (.t z T x)))
    (Z.L.lift (K.eval (originalAtom S.X.toGaussianModel P))) C
  have habs : -(1 / (4 * σ)) ≤
      ValuedLattice.rel (originalAtom S.X.toGaussianModel P (.t z T x)) (K.eval (originalAtom S.X.toGaussianModel P)) -
      ValuedLattice.rel (Z.L.lift (originalAtom S.X.toGaussianModel P (.t z T x)))
        (Z.L.lift (K.eval (originalAtom S.X.toGaussianModel P))) :=
    (abs_le.1 hlift.1).1
  have hBoxLoss : 3 / 2 * (Fintype.card (Coordinate dep) : ℝ) / σ + 1 / (4 * σ) ≤
      5 * Fintype.card (Coordinate dep) / σ := by
    rw [div_add_div _ _ hσ.ne' (by positivity), div_le_div_iff₀ (by positivity) hσ]
    nlinarith
  have hsplit : ((leafCount K : ℝ) + 1) * (5 * (Fintype.card (Coordinate dep) : ℝ) / σ) =
      (leafCount K : ℝ) * (5 * Fintype.card (Coordinate dep) / σ) + 5 * Fintype.card (Coordinate dep) / σ := by ring
  linarith

end PrimeGeometry.Estimates

end RationalAbcReading.LocalGeometry
