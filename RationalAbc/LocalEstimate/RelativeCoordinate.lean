import RationalAbc.LocalEstimate.RelativeShifts

/-!
# How much length can one coordinate shift kill?

Project 11, P.M28370. Reading of Alpöge–Anonymous–Claude.
For a coordinate β not yet shifted, apply the shift to the power
p raised to its level times ⌈N⌉. This moves its grid weight by ⌈N⌉.
Control the kernel by a polynomial in the shift with constant term one.
On a subspace killed by a power of the shift, a Bézout identity recovers
the input even after projecting away the overflow region.

Under the scale and lift-length hypotheses the remaining loss is bounded
by an exponentially discounted enlarged box, a tail and 1/(2σ).
-/

noncomputable section
namespace RationalAbcReading.LocalGeometry
open MeasureTheory
open scoped NNReal BigOperators
namespace PrimeGeometry.Estimates
open LinearSystems LinearSystems.ValuedSpace LinearSystems.SubmoduleModel
open LinearSystems.Coordinates.GaussianGrid (PrimeFieldClosure PairSample gaussianPairs GridProjections GaussianModel BoxParameters slotLevel pairSum)
open LinearSystems.Coordinates.WittCoordinates (Coordinate)

private theorem length_inf_le_of_split {L : Type*} [CompleteValuedLattice L] {V V' Y T E Z : L} (hV : IsCompl V V')
    (hY : Y = Y ⊓ V ⊔ Y ⊓ V') (hE : E ≤ V) (hCover : Z ≤ Y ⊔ V' ⊔ T) :
    val (E ⊓ Z) ≤ val (E ⊓ Y) + val T := by
  have cut : V ⊓ (Y ⊔ V') ≤ Y := by
    have h : Y ⊔ V' ≤ Y ⊓ V ⊔ V' :=
      sup_le (hY.le.trans (sup_le_sup_left inf_le_right _)) le_sup_right
    refine (inf_le_inf_left V h).trans ?_
    rw [inf_comm, sup_inf_assoc_of_le _ inf_le_right, hV.symm.inf_eq_bot, sup_bot_eq]
    exact inf_le_left
  have h₁ : val (E ⊓ Z) ≤ val (E ⊓ (Y ⊔ V' ⊔ T)) := ValuedLattice.val_mono (inf_le_inf_left E hCover)
  have h₂ := ValuedLattice.val_inf_sub_le_of_le E (le_sup_left : Y ⊔ V' ≤ Y ⊔ V' ⊔ T)
  have h₃ := ValuedLattice.valuation_sup_add_inf (Y ⊔ V') T
  have h₄ := CompleteValuedLattice.val_nonneg ((Y ⊔ V') ⊓ T)
  have h₅ : val (E ⊓ (Y ⊔ V')) ≤ val (E ⊓ Y) :=
    ValuedLattice.val_mono (le_inf inf_le_left ((inf_le_inf_right _ hE).trans cut))
  linarith

private theorem measurableSet_forall_coordinates {B Ω : Type} [Finite B] [MeasurableSpace Ω] {q : B → Ω → Prop}
    (h : ∀ β, MeasurableSet {ω | q β ω}) : MeasurableSet {ω | ∀ β, q β ω} := by
  rw [Set.ofPred_forall]
  exact MeasurableSet.iInter h

section PolynomialAction
variable {K : Type} [Field K] {M : ValuedSpace.{0} K}

private theorem image_aeval_le_of_killed {g : M.toSubmoduleModel.endomorphismAlgebra} (f : Polynomial K) {n : ℕ} {A B : M.Sub Unit}
    (hA : A ≤ Sub.comapEnd (g ^ n) ⊥) (h : ∀ i ≤ n, A.mapEnd (g ^ i) ≤ B) :
    A.mapEnd (Polynomial.aeval g f) ≤ B := by
  rw [Polynomial.aeval_eq_sum_range]
  refine Sub.mapEnd_sum_le fun i _ => (Sub.mapEnd_smul_le _ _ _).trans ?_
  rcases le_total i n with hi | hi
  · exact h i hi
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hi
    rw [pow_add, Sub.mapEnd_mul]
    exact ((Sub.mapEnd_mono _ ((Sub.gc_mapEnd_comapEnd _).l_le hA)).trans (Sub.mapEnd_bot _).le).trans bot_le

private theorem image_aeval_le_of_stable {g : M.toSubmoduleModel.endomorphismAlgebra} (f : Polynomial K) {A : M.Sub Unit}
    (hA : A.mapEnd g ≤ A) : A.mapEnd (Polynomial.aeval g f) ≤ A := by
  have pow : ∀ i : ℕ, A.mapEnd (g ^ i) ≤ A := by
    intro i
    induction i with
    | zero => rw [pow_zero, Sub.mapEnd_one]
    | succ i ih =>
      rw [pow_succ, Sub.mapEnd_mul]
      exact (Sub.mapEnd_mono _ hA).trans ih
  rw [Polynomial.aeval_eq_sum_range]
  exact Sub.mapEnd_sum_le fun i _ => (Sub.mapEnd_smul_le _ _ _).trans (pow i)

private theorem image_project_le_of_graded {ι : Type} {G : GridProjections M ι} {S : M.Sub Unit} (hS : G.IsGridStable S)
    (s : Set ι) : S.mapEnd (G.projectGrid s) ≤ S := by
  classical
  unfold GridProjections.projectGrid Finsupp.sum
  refine Sub.mapEnd_sum_le fun i _ => ?_
  dsimp only
  split_ifs
  · exact hS i
  · exact (Sub.mapEnd_zero S).trans_le bot_le
private theorem length_project_aeval_eq {ι : Type} {G : GridProjections M ι} {H U : Set ι} (hdisj : Disjoint H U)
    {g : M.toSubmoduleModel.endomorphismAlgebra} (hU : (G.gridSpace U).mapEnd g ≤ G.gridSpace U)
    (hUnionStable : (G.gridSpace (H ∪ U)).mapEnd g ≤ G.gridSpace (H ∪ U))
    {f : Polynomial K} (hf : f.coeff 0 = 1) {h : ℕ} {A : M.Sub Unit} (hInBox : A ≤ G.gridSpace H)
    (hA : A ≤ Sub.comapEnd (g ^ h) ⊥) :
    subspaceLength A = subspaceLength ((A.mapEnd (Polynomial.aeval g f)).mapEnd (G.projectGrid H)) := by
  set F := Polynomial.aeval g f with hF
  have project_idem : ∀ s, G.projectGrid s * G.projectGrid s = G.projectGrid s := fun s => by rw [G.projectGrid_mul, Set.inter_self]
  set B := A ⊓ Sub.comapEnd (G.projectGrid H * F) ⊥ with hB
  have hImageOverflow : B.mapEnd F ≤ G.gridSpace U := by
    rw [Sub.mapEnd_le_iff]
    intro x hx
    have h₁ := image_aeval_le_of_stable f hUnionStable
      ⟨x, (inf_le_left.trans (hInBox.trans (G.gridSpace_mono fun t ht _ => Or.inl ht))) hx, rfl⟩
    have h₂ : (G.projectGrid H).1 (F.1 (x ())) = 0 := congrFun (Sub.mem_bot2.1 (Sub.mem_comapEnd.1 hx.2)) ()
    change _ ∈ (Sub.mapEnd (G.projectGrid (H ∪ U)) ⊤).1 at h₁
    change _ ∈ (Sub.mapEnd (G.projectGrid U) ⊤).1
    rw [Sub.mem_mapEnd_top_iff_fixed (project_idem _)] at h₁ ⊢
    rintro ⟨⟩
    have h₃ := h₁ ()
    rw [G.projectGrid_union hdisj] at h₃
    change (G.projectGrid H).1 (F.1 (x ())) + (G.projectGrid U).1 (F.1 (x ())) = F.1 (x ()) at h₃
    rw [h₂, zero_add] at h₃
    exact h₃
  have hCoprime : IsCoprime f Polynomial.X := ⟨1, -f.divX, by
    have e₀ := Polynomial.X_mul_divX_add f
    rw [hf, Polynomial.C_1] at e₀
    linear_combination -e₀⟩
  obtain ⟨u, w, huw⟩ := hCoprime.pow_right (n := h)
  have one : Polynomial.aeval g u * F + Polynomial.aeval g w * g ^ h = 1 := by
    simpa [hF] using congrArg (Polynomial.aeval g) huw
  have hInOverflow : B ≤ G.gridSpace U := by
    refine (Sub.mapEnd_one B).ge.trans ?_
    rw [← one]
    refine (Sub.mapEnd_add_le _ _ _).trans (sup_le ?_ ?_) <;> rw [Sub.mapEnd_mul]
    · exact (Sub.mapEnd_mono _ hImageOverflow).trans (image_aeval_le_of_stable u hU)
    · exact (Sub.mapEnd_mono _ ((Sub.gc_mapEnd_comapEnd _).l_le (inf_le_left.trans hA))).trans
        ((Sub.mapEnd_bot _).trans_le bot_le)
  have hB0 : B = ⊥ := by
    have h₁ := le_inf (inf_le_left.trans hInBox) hInOverflow
    rwa [← G.gridSpace_inter, hdisj.inter_eq, G.gridSpace_empty, le_bot_iff] at h₁
  have h₁ := dim_eq_endo_add_ker (G.projectGrid H * F) A
  rwa [← hB, hB0, dim_bot, add_zero, Sub.mapEnd_mul] at h₁
end PolynomialAction

section CoordinateShift
variable {p : ℕ} [Fact p.Prime] {ι : Type} [DecidableEq ι] {dep : ι → ℕ}

private theorem coordinateWeight_add_single (t : Coordinate dep → ℕ) (β β' : Coordinate dep) (i : ℕ) :
    coordinateWeight p (t + Pi.single β (p ^ β.1.2 * i)) β' =
      coordinateWeight p t β' + if β' = β then (i : ℝ) else 0 := by
  unfold coordinateWeight
  rcases eq_or_ne β' β with rfl | h
  · have hp : (p : ℝ) ^ β'.1.2 ≠ 0 :=
      pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)
    simp only [Pi.add_apply, Pi.single_eq_same, ite_true]
    push_cast
    field_simp
  · simp [h]

private theorem shift_pow_project_single (Z : GradedWittAction p dep) (β : Coordinate dep) (k : ℕ) (t : Coordinate dep → ℕ) :
    Z.ν β ^ k * Z.G.π t = Z.G.π (t + Pi.single β k) * Z.ν β ^ k := by
  induction k generalizing t with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, mul_assoc, Z.generator_step, ← mul_assoc, ih, mul_assoc, ← pow_succ, add_assoc,
      ← Pi.single_add, add_comm 1 k]

private theorem image_gridRange_le_of_coordinate_shift (Z : GradedWittAction p dep) (β : Coordinate dep) (i : ℕ)
    {H H' : Set (Coordinate dep → ℕ)} (h : ∀ t ∈ H, ∀ t' : Coordinate dep → ℕ,
      (∀ β', coordinateWeight p t' β' = coordinateWeight p t β' + if β' = β then (i : ℝ) else 0) → t' ∈ H') :
    (Z.G.gridSpace H).mapEnd ((Z.ν β ^ p ^ β.1.2) ^ i) ≤ Z.G.gridSpace H' := by
  rw [← pow_mul]
  refine (Z.G.mapEnd_gridSpace_le_image (φ := (· + Pi.single β (p ^ β.1.2 * i))) (fun t => ?_) H).trans
    (Z.G.gridSpace_mono ?_)
  · conv_lhs => rw [← Z.G.idem t, ← mul_assoc, shift_pow_project_single]
  · rintro _ ⟨t, ht, rfl⟩ -
    exact h t ht _ (coordinateWeight_add_single t β · i)
end CoordinateShift

theorem coordinateKernelBound : CoordinateKernelInput := by
  intro scale len p _ ι _ _ dep n a e σ S I β hβ
  set b := Fintype.card (Coordinate dep)
  set P := boxParameters b n a e σ
  obtain ⟨hDelta, hN, -, hSigma, -, -, -, -⟩ := scale b n a e σ P S.sizes rfl
  have hb1 : (1 : ℝ) ≤ b := by exact_mod_cast S.sizes.blocks
  have ha : 3 ≤ a := S.sizes.tail.1
  have hA : P.A = n * a * σ := rfl
  set h := ⌈P.N⌉₊
  have hhN : (h : ℝ) < P.N + 1 := Nat.ceil_lt_add_one (by linarith)
  have hNonneg : (0 : ℝ) ≤ h := Nat.cast_nonneg h
  have hσ : 0 < σ := by linarith
  have hn : (β.1.2 : ℝ) + 1 ≤ n := by
    have h₁ := β.2
    have h₂ := (S.depth β.1.1).2
    exact_mod_cast (by omega : β.1.2 + 1 ≤ n)
  have hn1 : (1 : ℝ) ≤ n := by linarith [Nat.cast_nonneg (α := ℝ) β.1.2]
  set q := p ^ β.1.2
  obtain ⟨f, hfOne, hf⟩ := S.Z.last β
  set g := S.Z.ν β ^ q with hg
  set F := Polynomial.aeval g f
  set H : Set (Coordinate dep → ℕ) := {t | ∀ β', coordinateWeight p t β' - (if β' ∈ I then (h : ℝ) else 0) ∈
    Set.Ico (P.Δ + 3) (2 * P.Δ + 3)}
  set U : Set (Coordinate dep → ℕ) := {t | (∀ β' ≠ β, coordinateWeight p t β' - (if β' ∈ I then (h : ℝ) else 0) ∈
    Set.Ico (P.Δ + 3) (2 * P.Δ + 3)) ∧ 2 * P.Δ + 3 ≤ coordinateWeight p t β}
  have hBetaWeight : ∀ t ∈ H, coordinateWeight p t β ∈ Set.Ico (P.Δ + 3) (2 * P.Δ + 3) := fun t ht => by
    simpa [hβ] using ht β
  have hdisj : Disjoint H U :=
    Set.disjoint_left.2 fun t ht hu => by linarith [(hBetaWeight t ht).2, hu.2]
  set V := S.Z.G.gridSpace H ⊓ Sub.comapEnd (S.Z.ν β ^ (q * h)) ⊥
  have hKilled : V ≤ Sub.comapEnd (g ^ h) ⊥ := by rw [hg, ← pow_mul]; exact inf_le_right
  have hSupported : V ≤ S.Z.G.gridSpace H := inf_le_left
  have hOverflowStable : (S.Z.G.gridSpace U).mapEnd g ≤ S.Z.G.gridSpace U := by
    have := image_gridRange_le_of_coordinate_shift S.Z.toGradedWittAction β 1 (H := U) (H' := U) fun t ht t' ht' => by
      refine ⟨fun β' hne => ?_, ?_⟩
      · simp only [ht' β', hne, ↓reduceIte, add_zero]
        exact ht.1 β' hne
      · simp only [ht' β, ↓reduceIte, Nat.cast_one]
        linarith [ht.2]
    rwa [pow_one] at this
  have hUnionStable : (S.Z.G.gridSpace (H ∪ U)).mapEnd g ≤ S.Z.G.gridSpace (H ∪ U) := by
    have := image_gridRange_le_of_coordinate_shift S.Z.toGradedWittAction β 1 (H := H ∪ U) (H' := H ∪ U) fun t ht t' ht' => by
      have other : ∀ β' ≠ β, coordinateWeight p t' β' = coordinateWeight p t β' := fun β' hne => by
        simp only [ht' β', hne, ↓reduceIte, add_zero]
      have top : coordinateWeight p t' β = coordinateWeight p t β + 1 := by
        simp only [ht' β, ↓reduceIte, Nat.cast_one]
      rcases ht with ht | ht
      · by_cases hlt : coordinateWeight p t' β < 2 * P.Δ + 3
        · refine Or.inl fun β' => ?_
          rcases eq_or_ne β' β with rfl | hne
          · simp only [hβ, ↓reduceIte, sub_zero]
            exact ⟨by linarith [(hBetaWeight t ht).1], hlt⟩
          · rw [other β' hne]
            exact ht β'
        · exact Or.inr ⟨fun β' hne => (other β' hne).symm ▸ ht β', not_lt.1 hlt⟩
      · exact Or.inr ⟨fun β' hne => (other β' hne).symm ▸ ht.1 β' hne, by linarith [ht.2]⟩
    rwa [pow_one] at this
  have step₁ : subspaceLength V = subspaceLength ((V.mapEnd F).mapEnd (S.Z.G.projectGrid H)) :=
    length_project_aeval_eq hdisj hOverflowStable hUnionStable hfOne hSupported hKilled
  set a' := P.A - P.Δ - 9 with ha'
  set a₀ := P.A - P.Δ - h - 6 with ha₀
  set shiftedCell := S.X.Y (Pi.single β (p ^ β.1.2)) (Pi.single β 1) 0 a'
  set Ξ := S.X.Ξ β (a₀ + a')
  set E := P.truncatedStrip ∩ {ω : PairSample (Coordinate dep) | a₀ ≤ (ω β).1}
  set wideBox := P.truncatedStrip ∩ {ω : PairSample (Coordinate dep) | ∀ β', P.y ω β' - (if β' ∈ I then (h : ℝ) else 0) ∈
    Set.Icc P.Δ (2 * P.Δ + 6)}
  set T := {ω : PairSample (Coordinate dep) | ∃ β', P.R ≤ (ω β').2} with hT
  have mTrunc : MeasurableSet (P.truncatedStrip : Set (PairSample (Coordinate dep))) := P.measurable_truncatedStrip
  have mOuter : MeasurableSet (P.outerRegion : Set (PairSample (Coordinate dep))) := P.measurable_outerRegion
  have mStrip : MeasurableSet (P.uncutStrip : Set (PairSample (Coordinate dep))) := P.measurable_uncutStrip
  have mCut : MeasurableSet {ω : PairSample (Coordinate dep) | a₀ ≤ (ω β).1} :=
    measurableSet_le measurable_const (by fun_prop)
  have mE : MeasurableSet E := mTrunc.inter mCut
  have my := P.measurable_y (B := Coordinate dep)
  have myCoord : ∀ β', Measurable fun ω : PairSample (Coordinate dep) => P.y ω β' :=
    fun β' => (measurable_pi_apply β').comp my
  have mWide : MeasurableSet wideBox :=
    mTrunc.inter (measurableSet_forall_coordinates fun β' => (myCoord β').sub_const _ measurableSet_Icc)
  have mNear : ∀ τ : Coordinate dep → ℝ,
      MeasurableSet (P.truncatedStrip ∩ {ω : PairSample (Coordinate dep) | ∀ β', |P.y ω β' - τ β'| ≤ 3}) :=
    fun τ => mTrunc.inter (measurableSet_forall_coordinates fun β' =>
      measurableSet_le (continuous_abs.measurable.comp ((myCoord β').sub_const _)) measurable_const)
  have mTail : MeasurableSet T := by
    rw [hT, Set.ofPred_exists]
    exact MeasurableSet.iUnion fun β' => measurableSet_le measurable_const (by fun_prop)
  have truncSubset : P.truncatedStrip ⊆ (P.outerRegion : Set (PairSample (Coordinate dep))) := fun ω hω β' => ⟨(hω.1 β').1, (hω.2 β').1⟩
  have hCellE : S.X.C.cell E ≤ S.X.M P :=
    S.X.C.cell_mono_ae mE mOuter (LE.le.eventuallySubset (Set.inter_subset_left.trans truncSubset))
  set W := V.mapEnd F
  set liftedCut := S.Z.L.lift Ξ
  have hWY : W ≤ S.Z.L.lift shiftedCell := by
    refine (Sub.mapEnd_mono _ hSupported).trans (S.Z.G.mapEnd_gridSpace_le fun t ht => hf t a' ?_)
    linarith [(hBetaWeight t ht).2]
  have hWE : W ≤ S.Z.L.lift (S.X.C.cell E) := by
    refine image_aeval_le_of_killed f hKilled fun i hi => ?_
    refine (Sub.mapEnd_mono _ hSupported).trans ((image_gridRange_le_of_coordinate_shift S.Z.toGradedWittAction β i
      (H' := {t' | ∃ t ∈ H, ∀ β',
        coordinateWeight p t' β' = coordinateWeight p t β' + if β' = β then (i : ℝ) else 0})
      fun t ht t' ht' => ⟨t, ht, ht'⟩).trans (S.Z.G.gridSpace_le fun t' ht' => ?_))
    obtain ⟨t, ht, ht'⟩ := ht'
    refine (S.Z.L.le_lift t').trans (S.Z.L.mono (S.X.C.cell_mono_ae (mNear _) mE
      (LE.le.eventuallySubset fun ω hω => ⟨hω.1, ?_⟩)))
    have h₁ := (abs_le.1 (hω.2 β)).2
    simp only [ht' β, ↓reduceIte, BoxParameters.y] at h₁
    have h₂ := (hBetaWeight t ht).2
    have h₃ : (i : ℝ) ≤ h := by exact_mod_cast hi
    change a₀ ≤ (ω β).1
    linarith
  have discarded_le : S.X.liftBase P ≤ S.X.C.cell P.uncutStripᶜ ⊔ S.X.C.cell T := by
    rw [← S.X.C.cellUnion _ _ mStrip.compl mTail]
    refine S.X.C.cell_mono_ae (mOuter.diff mTrunc) (mStrip.compl.union mTail)
      (LE.le.eventuallySubset fun ω hω => ?_)
    by_contra hOutside
    simp only [Set.mem_union, Set.mem_compl_iff, not_or, not_not, hT, Set.mem_ofPred_eq, not_exists,
      not_le] at hOutside
    exact hω.2 ⟨hOutside.1, fun β' => ⟨(hω.1 β').2, hOutside.2 β'⟩⟩
  have keep : shiftedCell = shiftedCell ⊓ S.X.C.cell P.uncutStrip ⊔ shiftedCell ⊓ S.X.C.cell P.uncutStripᶜ :=
    S.X.shifted_step_split_sum_cell β a' {v | ∀ β', P.A ≤ v β' ∧ v β' < P.A + P.Δ} (measurableSet_forall_coordinates fun β' =>
      (measurableSet_le measurable_const (measurable_pi_apply β')).inter
        (measurableSet_lt (measurable_pi_apply β') measurable_const))
  set Q := S.X.C.cell E ⊓ (shiftedCell ⊓ S.X.M P ⊔ S.X.liftBase P)
  have hQ : Q ≤ S.X.M P := inf_le_left.trans hCellE
  have hLengthQ : subspaceLength Q ≤ subspaceLength (S.X.C.cell E ⊓ shiftedCell) + subspaceLength (S.X.C.cell T) :=
    length_inf_le_of_split (S.X.C.cell_isCompl mStrip) keep
      (S.X.C.cell_mono_ae mE mStrip (LE.le.eventuallySubset fun ω hω => hω.1.1))
      (by rw [sup_assoc]; exact sup_le_sup inf_le_left discarded_le)
  have hTailLength : subspaceLength (S.X.C.cell T) = (gaussianPairs (slotLevel dep) (σ ^ 2)).real T := by
    rw [← ValuedSpace.val_eq_dim, S.X.C.valCell T mTail, S.X.law]
  have hKept : S.X.C.cell E ⊓ shiftedCell ≤ Q ⊓ Ξ :=
    le_inf (le_inf inf_le_left (le_sup_of_le_left (le_inf inf_le_right (inf_le_left.trans hCellE))))
      ((inf_le_inf_right _
        (S.X.C.cell_mono_ae mE mCut (LE.le.eventuallySubset Set.inter_subset_right))).trans
          (S.X.inf_le β a₀ a'))
  have hTailLoss : subspaceLength W - subspaceLength (W ⊓ liftedCut) ≤ (gaussianPairs (slotLevel dep) (σ ^ 2)).real T + 1 / (4 * σ) := by
    have hWQ : W ≤ S.Z.L.lift Q := by
      have h₁ := le_inf hWE hWY
      rwa [← S.Z.L.lift_restrict shiftedCell, ← S.Z.L.lift_inf _ _ le_sup_right] at h₁
    have m₁ := length_modular W liftedCut
    have m₂ := length_modular (S.Z.L.lift Q) liftedCut
    have m₃ := length_mono (sup_le_sup_right hWQ liftedCut)
    have m₄ := length_mono (le_inf (S.Z.L.mono inf_le_left) (S.Z.L.mono inf_le_right) :
      S.Z.L.lift (Q ⊓ Ξ) ≤ S.Z.L.lift Q ⊓ liftedCut)
    have hLiftLoss := (len p (Coordinate dep) (slotLevel dep) S.Ω S.Z.N (σ ^ 2) (1 / (4 * σ)) 3 S.X.toGaussianModel P S.Z.G
      (coordinateWeight p) S.Z.L Q (Q ⊓ Ξ) hQ).2 inf_le_left
    have hIntersection := length_mono hKept
    linarith
  have hGaussian : subspaceLength (liftedCut ⊓ S.Z.G.gridSpace H) ≤
      Real.exp (-(a - 1) ^ 2 / 4) * (gaussianPairs (slotLevel dep) (σ ^ 2)).real wideBox + 1 / (4 * σ) := by
    have hBoxLift : S.Z.G.gridSpace H ≤ S.Z.L.lift (S.X.C.cell wideBox) := by
      refine S.Z.G.gridSpace_le fun t ht => (S.Z.L.le_lift t).trans (S.Z.L.mono (S.X.C.cell_mono_ae
        (mNear _) mWide (LE.le.eventuallySubset fun ω hω => ⟨hω.1, fun β' => ?_⟩)))
      have h₁ := abs_le.1 (hω.2 β')
      have h₂ := ht β'
      exact ⟨by linarith [h₂.1], by linarith [h₂.2]⟩
    have hDiscarded : S.X.liftBase P ≤ S.X.C.cell wideBoxᶜ :=
      S.X.C.cell_mono_ae (mOuter.diff mTrunc) mWide.compl (LE.le.eventuallySubset fun ω hω hOutside => hω.2 hOutside.1)
    set S₂ := S.X.C.cell wideBox ⊓ (Ξ ⊓ S.X.M P ⊔ S.X.liftBase P) with hS₂
    have h₁ : liftedCut ⊓ S.Z.G.gridSpace H ≤ S.Z.L.lift S₂ := by
      rw [hS₂, S.Z.L.lift_inf _ _ le_sup_right, S.Z.L.lift_restrict]
      exact le_inf (inf_le_right.trans hBoxLift) inf_le_left
    have h₂ := (Set.mem_Icc.1 (S.Z.L.length S₂)).2
    have h₃ : subspaceLength S₂ ≤ subspaceLength (S.X.C.cell wideBox ⊓ Ξ) + subspaceLength (⊥ : S.Ω.Sub Unit) :=
      length_inf_le_of_split (S.X.C.cell_isCompl mWide) (S.X.respects_cells β _ wideBox mWide) le_rfl
        (sup_le (inf_le_left.trans (le_sup_left.trans le_sup_left))
          (hDiscarded.trans (le_sup_right.trans le_sup_left)))
    rw [dim_bot, add_zero] at h₃
    have h₄ := S.X.tail β wideBox (a₀ + a') ((a - 1) * σ) mWide (mul_nonneg (by linarith) hσ.le)
      fun ω hω => by
      obtain ⟨hTrunc, hy⟩ := hω
      have hYBeta := hy β
      simp only [hβ, ↓reduceIte, sub_zero, BoxParameters.y, Set.mem_Icc] at hYBeta
      have hUpperStrip := (hTrunc.1 β).2
      simp only [pairSum] at hUpperStrip
      have hLevel : (slotLevel dep β : ℝ) = β.1.2 := rfl
      rw [hLevel]
      have hLevelNonneg : (0 : ℝ) ≤ β.1.2 := Nat.cast_nonneg _
      have hJ1 : (0 : ℝ) < β.1.2 + 1 := by linarith
      suffices (β.1.2 * (ω β).1 + (ω β).2) / (β.1.2 + 1) ≤ a₀ + a' - (a - 1) * σ - (ω β).1 by
        linarith
      rw [div_le_iff₀ hJ1]
      have hQ : 0 ≤ 2 * P.Δ + h + 15 + (a - 1) * σ := by
        linarith [mul_nonneg (by linarith : (0 : ℝ) ≤ a - 1) hσ.le]
      have p₁ : 0 ≤ (n - (β.1.2 + 1)) * (2 * P.Δ + h + 15 + (a - 1) * σ) :=
        mul_nonneg (by linarith) hQ
      have p₂ : 0 ≤ (n - 1) * (σ - 2 * P.Δ - h - 15) := mul_nonneg (by linarith) (by linarith)
      have p₃ : 0 ≤ (2 * β.1.2 + 1) * (n * a * σ - (ω β).1) :=
        mul_nonneg (by linarith) (by linarith)
      have lin : (ω β).2 ≤ σ - 2 * P.Δ - h - 15 := by linarith
      rw [ha₀, ha', hA]
      linear_combination p₁ + p₂ + p₃ + lin
    rw [S.X.law] at h₄
    have hExponent : -((a - 1) * σ) ^ 2 / (4 * σ ^ 2) = -(a - 1) ^ 2 / 4 := by
      have := hσ.ne'
      field_simp
    rw [hExponent] at h₄
    have h₅ := length_mono h₁
    have h₆ := length_nonneg (S₂ ⊓ S.X.liftBase P)
    have h₇ := length_mono (inf_le_left : S₂ ⊓ S.X.M P ≤ S₂)
    have h₈ := length_mono (inf_comm (S.X.C.cell wideBox) Ξ ▸ le_rfl : S.X.C.cell wideBox ⊓ Ξ ≤ S.X.C.cell wideBox ⊓ Ξ)
    linarith
  have hη : 1 / (4 * σ) + 1 / (4 * σ) = 1 / (2 * σ) := by
    have := hσ.ne'
    field_simp
    ring
  have e₁ := dim_eq_endo_add_ker (S.Z.G.projectGrid H) W
  have e₂ := dim_eq_endo_add_ker (S.Z.G.projectGrid H) (W ⊓ liftedCut)
  have e₃ := length_mono (inf_le_inf_right (Sub.comapEnd (S.Z.G.projectGrid H) ⊥) (inf_le_left : W ⊓ liftedCut ≤ W))
  have e₄ : (W ⊓ liftedCut).mapEnd (S.Z.G.projectGrid H) ≤ liftedCut ⊓ S.Z.G.gridSpace H :=
    le_inf ((Sub.mapEnd_mono _ inf_le_right).trans
      (image_project_le_of_graded (S.Z.L.respects_grid _ (S.X.respects_cells β _)) H)) (Sub.mapEnd_mono _ le_top)
  have e₅ := length_mono e₄
  have e₆ := length_nonneg (W ⊓ liftedCut ⊓ Sub.comapEnd (S.Z.G.projectGrid H) ⊥)
  rw [step₁]
  linarith

end PrimeGeometry.Estimates

end RationalAbcReading.LocalGeometry
