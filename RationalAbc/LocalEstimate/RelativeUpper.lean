import RationalAbc.LocalEstimate.RelativeModel

/-!
# An upper bound from translated polynomial spans

Project 11, P.M76110. Reading of Alpöge–Anonymous–Claude.
Decompose the target evaluation polynomial into translates from
the list of sample points and a high dual-weight remainder. The
remainder lands in the boundary space. The shifted low-weight
parts land in the corresponding threshold spaces. This proves a
containment after lifting, leaving the single threshold and length
errors to pay. The bound is independent of the list length.

UpperBoundInput assumes the polynomial span, weight and geometry bounds.
P.M36453:26 defines CoordPolynomial. P.M31764:94 defines boundarySpace.
-/

noncomputable section
namespace RationalAbcReading.LocalGeometry
open scoped BigOperators
namespace PrimeGeometry.Estimates
open LinearSystems LinearSystems.ValuedSpace LinearSystems.SubmoduleModel
open LinearSystems.Coordinates (LatticeExpression)
open LinearSystems.Coordinates.GaussianGrid (PrimeFieldClosure GridProjections coordinatesOverSlots slotLevel)
open LinearSystems.Coordinates.WittCoordinates (WittMultiIndex Coordinate CoordPolynomial dualIndexWeight dualWeightLE dualWeightGE indicatorWeight)

section ThresholdJoin
variable {ι V : Type} {L : Type*} [Lattice L]

private theorem atom_le_thresholdJoin (f : Constraint ι V → L) (w : V) (ws : List V) (T : Finset ι)
    (θ : ℝ) :
    ∀ v ∈ w :: ws, f (.t v T θ) ≤ (thresholdJoin w ws T θ).eval f := by
  intro v hMember
  unfold thresholdJoin LatticeExpression.joinList
  induction ws with
  | nil =>
    rw [List.mem_singleton] at hMember
    subst hMember
    rfl
  | cons u us ih =>
    simp only [List.map_cons, List.foldr_cons, LatticeExpression.eval]
    rcases List.mem_cons.1 hMember with rfl | hv'
    · exact (ih List.mem_cons_self).trans le_sup_right
    · rcases List.mem_cons.1 hv' with rfl | hv''
      · exact le_sup_left
      · exact (ih (List.mem_cons_of_mem _ hv'')).trans le_sup_right

private theorem thresholdJoin_all (q : Constraint ι V → Prop) (w : V) (ws : List V) (T : Finset ι)
    (θ : ℝ) (h : ∀ v, q (.t v T θ)) : (thresholdJoin w ws T θ).everyAtom q := by
  unfold thresholdJoin LatticeExpression.joinList
  induction ws with
  | nil => exact h w
  | cons u us ih =>
    simp only [List.map_cons, List.foldr_cons, LatticeExpression.everyAtom]
    exact ⟨h u, ih⟩
end ThresholdJoin

section Cells
variable {p : ℕ} {ι : Type} {dep : ι → ℕ}

private theorem image_le_of_block_support [Fact p.Prime] {N : ValuedSpace.{0} (PrimeFieldClosure p)} {κ : Type} (G : GridProjections N κ)
    (f : N.toSubmoduleModel.endomorphismAlgebra) {s s' : Set κ}
    (h : ∀ u t, t ∈ s → G.π u * f * G.π t ≠ 0 → u ∈ s') :
    (G.gridSpace s).mapEnd f ≤ G.gridSpace s' := by
  classical
  refine G.mapEnd_gridSpace_le fun t ht => ?_
  have hComplementZero : G.projectGrid s'ᶜ * f * G.π t = 0 := by
    simp only [GridProjections.projectGrid, Finsupp.sum, Finset.sum_mul]
    refine Finset.sum_eq_zero fun u _ => ?_
    split_ifs with hu
    · by_contra hne
      exact hu (h u t ht hne)
    · simp
  have hsplit : f * G.π t = G.projectGrid s' * (f * G.π t) := by
    have h1 : G.projectGrid s' + G.projectGrid s'ᶜ = 1 := by
      rw [← G.projectGrid_union disjoint_compl_right, Set.union_compl_self, G.projectGrid_univ]
    calc f * G.π t = (G.projectGrid s' + G.projectGrid s'ᶜ) * (f * G.π t) := by rw [h1, one_mul]
      _ = G.projectGrid s' * (f * G.π t) := by rw [add_mul, ← mul_assoc (G.projectGrid s'ᶜ), hComplementZero, add_zero]
  change (Sub.mapEnd (G.projectGrid {t}) ⊤).mapEnd f ≤ Sub.mapEnd (G.projectGrid s') ⊤
  rw [← Sub.mapEnd_mul, G.projectGrid_singleton, hsplit, Sub.mapEnd_mul]
  exact Sub.mapEnd_mono _ le_top

private theorem image_le_of_weight_shift [Fact p.Prime] [Fintype ι] [DecidableEq ι]
    (shift : ShiftAndUnits) (Z : GradedWittAction p dep) (ω : ι → ℝ) (φ : CoordPolynomial (PrimeFieldClosure p) dep)
    {s s' : Set (Coordinate dep → ℕ)}
    (h : ∀ a ∈ φ.support, ∀ u t, t ∈ s →
      weightedCoordinateSum p ω u = weightedCoordinateSum p ω t + dualIndexWeight p ω a → u ∈ s') :
    (Z.G.gridSpace s).mapEnd (Z.ϱ φ) ≤ Z.G.gridSpace s' := by
  refine image_le_of_block_support Z.G _ fun u t ht hne => ?_
  obtain ⟨a, ha, hne'⟩ :
      ∃ a ∈ φ.support, Z.G.π u * Z.ϱ (MvPolynomial.monomial a 1) * Z.G.π t ≠ 0 := by
    by_contra hZeroBlocks
    simp only [not_exists, not_and, ne_eq, not_not] at hZeroBlocks
    apply hne
    conv_lhs => rw [φ.as_sum]
    simp only [map_sum, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_eq_zero fun a ha => ?_
    have hm : MvPolynomial.monomial a (φ.coeff a) =
        φ.coeff a • MvPolynomial.monomial a (1 : PrimeFieldClosure p) := by
      rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
    rw [hm, map_smul, mul_smul_comm, smul_mul_assoc, hZeroBlocks a ha, smul_zero]
  exact h a ha u t ht ((shift p ι dep Z).1 a t u hne' ω)

private theorem gridWeight_indicator [Fintype ι] [DecidableEq ι] (T : Finset ι)
    (t : Coordinate dep → ℕ) :
    weightedCoordinateSum p (indicatorWeight T) t = ∑ β ∈ coordinatesOverSlots dep T, coordinateWeight p t β := by
  simp only [weightedCoordinateSum, indicatorWeight, coordinatesOverSlots, Finset.sum_filter, ite_mul, one_mul, zero_mul]

private theorem coordinateWeight_nonneg (t : Coordinate dep → ℕ) (β : Coordinate dep) : 0 ≤ coordinateWeight p t β := by
  unfold coordinateWeight
  positivity

private theorem gridWeight_one_nonneg [Fintype ι] (t : Coordinate dep → ℕ) :
    0 ≤ weightedCoordinateSum p (1 : ι → ℝ) t :=
  Finset.sum_nonneg fun β _ => by
    rw [Pi.one_apply, one_mul]
    exact coordinateWeight_nonneg t β
end Cells

theorem upperRelativeBound : UpperBoundInput := by
  intro scale shift len weightBounds thresholdBounds word point p _ ι _ _ dep n a e σ S z w ws T T' x x' hT hTT' hz
  set P := boxParameters (Fintype.card (Coordinate dep)) n a e σ
  obtain ⟨hΔ, hN, heN, hScale, -, -, hσ, -⟩ := scale _ n a e σ P S.sizes rfl
  set b : ℝ := (Fintype.card (Coordinate dep) : ℝ) with hb
  have hb1 : (1 : ℝ) ≤ b := by
    rw [hb]
    exact_mod_cast S.sizes.blocks
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast S.sizes.order
  have he := S.sizes.tolerance
  have hσ1 : 1 ≤ σ := by nlinarith
  have hSigmaPrime : σ ≤ p := (le_self_pow₀ hσ1 (by norm_num : (3 : ℕ) ≠ 0)).trans S.prime
  have hNpos : 0 < P.N := by linarith
  have hCutoff : (1 + e) * P.N ≤ p := by nlinarith
  obtain ⟨π, hπ⟩ := S.dist
  have hE :=
    point p ι dep π S.E hπ ((1 + e) * P.N) (x * P.N) z (w :: ws) T (mul_pos (by linarith) hNpos)
      hCutoff hz
  have hT' : T'.Nonempty := hT.mono hTT'
  have hWeight := weightBounds p ι dep n a e σ S
  have hW := word p ι dep n a e σ S (thresholdJoin w ws T (x + x' + e))
    (thresholdJoin_all _ w ws T _ fun _ => hT)
  have hThreshold := thresholdBounds p ι dep n a e σ S z T' x' hT'
  set liftedJoin := (thresholdJoin w ws T (x + x' + e)).eval S.Z.liftedAtom
  have hAtomJoin : ∀ v ∈ w :: ws, S.Z.liftedAtom (.t v T (x + x' + e)) ≤ liftedJoin :=
    atom_le_thresholdJoin S.Z.liftedAtom w ws T _
  have hTailJoin : S.Z.L.lift (S.X.boundarySpace P) ≤ liftedJoin := le_sup_right.trans (hAtomJoin w List.mem_cons_self)
  set sz : Set (Coordinate dep → ℕ) :=
    {t | ∑ β ∈ coordinatesOverSlots dep T', (coordinateWeight p t β - P.Δ + 6) ≤ x' * P.N} with hsz
  have hZero : (S.Z.G.gridSpace sz).mapEnd (S.Z.ϱ 0) ≤ liftedJoin := by
    rw [map_zero, Sub.mapEnd_zero]
    exact bot_le
  have hAdd : ∀ f g, (S.Z.G.gridSpace sz).mapEnd (S.Z.ϱ f) ≤ liftedJoin →
      (S.Z.G.gridSpace sz).mapEnd (S.Z.ϱ g) ≤ liftedJoin → (S.Z.G.gridSpace sz).mapEnd (S.Z.ϱ (f + g)) ≤ liftedJoin :=
    fun f g hf hg => by
    rw [map_add]
    exact (Sub.mapEnd_add_le _ _ _).trans (sup_le hf hg)
  have hsub : coordinatesOverSlots dep T ⊆ coordinatesOverSlots dep T' := fun β hβ => by
    simp only [coordinatesOverSlots, Finset.mem_filter] at hβ ⊢
    exact ⟨hβ.1, hTT' hβ.2⟩
  have hcard : ((coordinatesOverSlots dep T').card : ℝ) ≤ b := by
    rw [hb]
    exact_mod_cast Finset.card_le_univ _
  have hTranslatedImage : ∀ v ∈ w :: ws, ∀ φ ∈ dualWeightLE p dep (PrimeFieldClosure p) (indicatorWeight T) (x * P.N),
      (S.Z.G.gridSpace sz).mapEnd (S.Z.ϱ (S.E v * φ)) ≤ liftedJoin := by
    intro v hMember φ hφ
    rw [map_mul, Sub.mapEnd_mul]
    refine (Sub.mapEnd_mono _ (image_le_of_weight_shift shift S.Z.toGradedWittAction (indicatorWeight T) φ
      (s' := {t | ∑ β ∈ coordinatesOverSlots dep T, (coordinateWeight p t β - P.Δ + 6) ≤ (x + x' + e) * P.N})
      ?_)).trans
      (le_sup_left.trans (hAtomJoin v hMember))
    intro c hc u t ht hut
    have hc' : dualIndexWeight p (indicatorWeight T) c ≤ x * P.N := ((MvPolynomial.mem_restrictSupport_iff _).1 hφ) hc
    rw [gridWeight_indicator, gridWeight_indicator] at hut
    have hmono :
        ∑ β ∈ coordinatesOverSlots dep T, coordinateWeight p t β ≤ ∑ β ∈ coordinatesOverSlots dep T', coordinateWeight p t β :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub fun β _ _ => coordinateWeight_nonneg t β
    rw [hsz] at ht
    simp only [Set.mem_ofPred_eq, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
      nsmul_eq_mul] at ht ⊢
    have h1 : ((coordinatesOverSlots dep T').card : ℝ) * P.Δ ≤ b * P.Δ :=
      mul_le_mul_of_nonneg_right hcard (by linarith)
    have h2 : 0 ≤ ((coordinatesOverSlots dep T).card : ℝ) * (P.Δ - 6) :=
      mul_nonneg (Nat.cast_nonneg _) (by linarith)
    nlinarith
  have hHigh : ∀ χ ∈ dualWeightGE p dep (PrimeFieldClosure p) 1 ((1 + e) * P.N),
      (S.Z.G.gridSpace sz).mapEnd (S.Z.ϱ χ) ≤ liftedJoin := by
    intro χ hχ
    refine (image_le_of_weight_shift shift S.Z.toGradedWittAction 1 χ ?_).trans
      (hWeight.2.2.1.trans hTailJoin)
    intro c hc u t _ hut
    have hc' : (1 + e) * P.N ≤ dualIndexWeight p 1 c := ((MvPolynomial.mem_restrictSupport_iff _).1 hχ) hc
    have := gridWeight_one_nonneg (p := p) t
    simp only [Set.mem_ofPred_eq]
    linarith
  have hTargetJoin : S.Z.liftedAtom (.t z T' x') ≤ liftedJoin := by
    refine sup_le ?_ hTailJoin
    obtain ⟨y, hy, χ, hχ, hDecomp⟩ := Submodule.mem_sup.1 hE
    rw [← hDecomp]
    refine hAdd y χ ?_ (hHigh χ hχ)
    refine Submodule.iSup_induction _ (motive := fun f => (S.Z.G.gridSpace sz).mapEnd (S.Z.ϱ f) ≤ liftedJoin) hy
      (fun v f hf => ?_) hZero hAdd
    refine Submodule.iSup_induction _ (motive := fun f => (S.Z.G.gridSpace sz).mapEnd (S.Z.ϱ f) ≤ liftedJoin) hf
      (fun hMember g hg => ?_) hZero hAdd
    obtain ⟨φ, hφ, rfl⟩ := hg
    exact hTranslatedImage v hMember φ hφ
  set target := originalAtom S.X.toGaussianModel P (.t z T' x')
  set J := (thresholdJoin w ws T (x + x' + e)).eval (originalAtom S.X.toGaussianModel P)
  have hTargetOuter : target ≤ S.X.M P := sup_le inf_le_left hWeight.2.1
  have hDiscardedTarget : S.X.liftBase P ≤ target := hWeight.1.trans le_sup_right
  have hlen := ((len p (Coordinate dep) (slotLevel dep) S.Ω S.Z.N (σ ^ 2) (1 / (4 * σ)) 3 S.X.toGaussianModel P S.Z.G
    (coordinateWeight p) S.Z.L target J hTargetOuter).1 hDiscardedTarget (hWeight.1.trans hW.1.1) hW.1.2).1
  have hrel : ValuedLattice.rel (S.Z.L.lift target) (S.Z.L.lift J) ≤
      ValuedLattice.rel (S.Z.L.lift target) (S.Z.liftedAtom (.t z T' x')) :=
    sub_le_sub_left (ValuedLattice.strict.monotone (inf_le_inf_left _ (hTargetJoin.trans hW.2.1))) _
  have hSigmaPos : 0 < σ := by linarith
  have hsum : (18 / 5 * b + 3 / 4) / σ + 1 / (4 * σ) = (18 / 5 * b + 1) / σ := by
    field_simp
    ring
  calc ValuedLattice.rel target J ≤ ValuedLattice.rel (S.Z.L.lift target) (S.Z.L.lift J) + 1 / (4 * σ) := by
        linarith [(abs_le.1 hlen).2]
    _ ≤ (18 / 5 * b + 3 / 4) / σ + 1 / (4 * σ) := by linarith [hThreshold.2]
    _ = (18 / 5 * b + 1) / σ := hsum
    _ ≤ 5 * b / σ := div_le_div_of_nonneg_right (by linarith) hSigmaPos.le

end PrimeGeometry.Estimates

end RationalAbcReading.LocalGeometry
