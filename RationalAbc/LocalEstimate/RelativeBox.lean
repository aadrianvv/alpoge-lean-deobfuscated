import RationalAbc.LocalEstimate.RelativeShifts

/-!
# Accumulating the losses across distinct coordinates

Project 11, P.M43350. Reading of Alpöge–Anonymous–Claude.
Each factor shifts one previously unused coordinate. Rank–nullity
charges one kernel loss per factor. For b coordinates the total loss
is at most v/2 + 3b/(2σ). BoxMeasureBounds (P.M57609:46) supplies
v ≥ 2 times the target mass, leaving at least the target mass
minus 3b/(2σ).

The theorem assumes scale, box measure and one-coordinate estimates.
-/

noncomputable section
namespace RationalAbcReading.LocalGeometry
open MeasureTheory
open scoped BigOperators
namespace PrimeGeometry.Estimates
open LinearSystems LinearSystems.ValuedSpace LinearSystems.SubmoduleModel
open LinearSystems.Coordinates.GaussianGrid (PrimeFieldClosure BoxParameters GaussianModel slotLevel gaussianPairs)
open LinearSystems.Coordinates.WittCoordinates (Coordinate)

section Chain
variable {K : Type} [Field K] {M : ValuedSpace.{0} K} {κ : Type} [DecidableEq κ]

private theorem kernel_and_image_of_product (V : Finset κ → M.Sub Unit) (f : κ → M.toSubmoduleModel.endomorphismAlgebra) (c : ℝ)
    (short : ∀ I β, β ∉ I → subspaceLength (V I ⊓ Sub.comapEnd (f β) ⊥) ≤ c)
    (hShift : ∀ I β, β ∉ I → (V I).mapEnd (f β) ≤ V (insert β I)) :
    ∀ l : List κ, l.Nodup → ∀ I, (∀ β ∈ l, β ∉ I) →
      subspaceLength (V I ⊓ Sub.comapEnd (l.map f).prod ⊥) ≤ l.length * c ∧
        (V I).mapEnd (l.map f).prod ≤ V (I ∪ l.toFinset)
  | [], _, I, _ => by
    have bot : Sub.comapEnd (1 : M.toSubmoduleModel.endomorphismAlgebra) (⊥ : M.Sub Unit) = ⊥ :=
      le_bot_iff.1 ((Sub.mapEnd_one _).ge.trans ((Sub.gc_mapEnd_comapEnd _).l_u_le _))
    simp [bot, dim_bot, Sub.mapEnd_one]
  | β :: l, hl, I, hI => by
    obtain ⟨hFresh, hl⟩ := List.nodup_cons.1 hl
    obtain ⟨ih₁, ih₂⟩ :=
      kernel_and_image_of_product V f c short hShift l hl I fun β' h => hI β' (List.mem_cons_of_mem _ h)
    have hβ : β ∉ I ∪ l.toFinset := by
      simp only [Finset.mem_union, List.mem_toFinset, not_or]
      exact ⟨hI β List.mem_cons_self, hFresh⟩
    rw [List.map_cons, List.prod_cons]
    refine ⟨?_, ?_⟩
    · rw [dim_eq_endo_add_ker (l.map f).prod, List.length_cons, Nat.cast_succ, add_one_mul, add_comm _ c]
      refine add_le_add ((length_mono (le_inf ?_ ?_)).trans (short _ β hβ))
        ((length_mono (inf_le_inf_right _ inf_le_left)).trans ih₁)
      · exact (Sub.mapEnd_mono _ inf_le_left).trans ih₂
      · refine (Sub.gc_mapEnd_comapEnd _).le_u ?_
        rw [← Sub.mapEnd_mul]
        exact (Sub.gc_mapEnd_comapEnd _).l_le inf_le_right
    · rw [Sub.mapEnd_mul, List.toFinset_cons, Finset.union_insert]
      exact (Sub.mapEnd_mono _ ih₂).trans (hShift _ β hβ)
end Chain

section Shift
variable {p : ℕ} [Fact p.Prime] {ι : Type} [DecidableEq ι] {dep : ι → ℕ}

private theorem shift_pow_project_smul (Z : GradedWittAction p dep) (β : Coordinate dep) (k : ℕ) (t : Coordinate dep → ℕ) :
    Z.ν β ^ k * Z.G.π t = Z.G.π (t + k • Pi.single β 1) * Z.ν β ^ k := by
  induction k generalizing t with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, mul_assoc, Z.generator_step, ← mul_assoc, ih, mul_assoc, succ_nsmul, add_assoc,
      add_comm (Pi.single β 1)]

private theorem image_shifted_box_le_insert (Z : GradedWittAction p dep) (h : ℕ) (lo hi : ℝ)
    (I : Finset (Coordinate dep)) (β : Coordinate dep) (hβ : β ∉ I) :
    (Z.G.gridSpace {t | ∀ β', coordinateWeight p t β' - (if β' ∈ I then (h : ℝ) else 0) ∈ Set.Ico lo hi}).mapEnd
        (Z.ν β ^ (p ^ β.1.2 * h)) ≤
      Z.G.gridSpace {t | ∀ β',
        coordinateWeight p t β' - (if β' ∈ insert β I then (h : ℝ) else 0) ∈ Set.Ico lo hi} := by
  refine (Z.G.mapEnd_gridSpace_le_image (φ := fun t => t + (p ^ β.1.2 * h) • Pi.single β 1)
    (fun t => ?_) _).trans (Z.G.gridSpace_mono ?_)
  · rw [shift_pow_project_smul, mul_assoc, shift_pow_project_smul, ← mul_assoc, Z.G.idem]
  · rintro _ ⟨t, ht, rfl⟩ - β'
    have hp : ((p : ℝ) ^ β.1.2) ≠ 0 :=
      pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)
    rcases eq_or_ne β' β with rfl | hne
    · have e : coordinateWeight p (t + (p ^ β'.1.2 * h) • Pi.single β' 1) β' = coordinateWeight p t β' + h := by
        simp only [coordinateWeight, Pi.add_apply, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one]
        push_cast
        field_simp
      have h₀ : coordinateWeight p t β' - (if β' ∈ I then (h : ℝ) else 0) ∈ Set.Ico lo hi := ht β'
      simp only [hβ, ↓reduceIte, sub_zero] at h₀
      change coordinateWeight p (t + (p ^ β'.1.2 * h) • Pi.single β' 1) β' - _ ∈ _
      simpa only [e, Finset.mem_insert_self, ↓reduceIte, add_sub_cancel_right] using h₀
    · have e : coordinateWeight p (t + (p ^ β.1.2 * h) • Pi.single β 1) β' = coordinateWeight p t β' := by
        simp [coordinateWeight, Pi.single_eq_of_ne hne]
      change coordinateWeight p (t + (p ^ β.1.2 * h) • Pi.single β 1) β' - _ ∈ _
      simp only [e, Finset.mem_insert, hne, false_or]
      exact ht β'
end Shift

theorem boxKernelLowerBound : BoxKernelInput := by
  intro _ box block p _ ι _ _ dep n a e σ S
  set P := boxParameters (Fintype.card (Coordinate dep)) n a e σ
  obtain ⟨v, hMass, hInner, hWide, htail⟩ := box ι dep n a e σ P (fun l => (S.depth l).2) S.sizes rfl
  have hv₀ : 0 ≤ v := by
    refine le_trans ?_ hMass
    have : 0 ≤ gaussianMassConstant dep n a e := by
      unfold gaussianMassConstant
      exact div_nonneg (Finset.prod_nonneg fun _ _ => by positivity) zero_le_two
    linarith
  set E := P.truncatedStrip ∩ {ω | ∀ β, P.Δ + 6 ≤ P.y ω β ∧ P.y ω β < 2 * P.Δ}
  have hE : MeasurableSet E := by
    have := P.measurable_y (B := Coordinate dep)
    refine P.measurable_truncatedStrip.inter ?_
    measurability
  have mass_le_lift : (gaussianPairs (slotLevel dep) (σ ^ 2)).real E ≤ subspaceLength (S.Z.L.lift (S.X.C.cell E)) := by
    have inner_inter_outer : E ∩ P.outerRegion = E :=
      Set.inter_eq_left.2 fun ω hω β => ⟨(hω.1.1 β).1, (hω.1.2 β).1⟩
    have inner_inter_discarded : E ∩ (P.outerRegion \ P.truncatedStrip) = ∅ :=
      Set.eq_empty_of_forall_notMem fun ω hω => hω.2.2 hω.1.1
    have cell : subspaceLength (S.X.C.cell E) = (gaussianPairs (slotLevel dep) (σ ^ 2)).real E := by
      rw [← S.X.law]
      exact S.X.C.valCell E hE
    have len := (S.Z.L.length (S.X.C.cell E)).1
    rw [GaussianModel.M, GaussianModel.liftBase, ← S.X.C.cellInter _ _ hE P.measurable_outerRegion,
      ← S.X.C.cellInter _ _ hE (P.measurable_outerRegion.diff P.measurable_truncatedStrip), inner_inter_outer, inner_inter_discarded,
      S.X.C.cell_empty, dim_bot, sub_zero, cell] at len
    linarith
  have hBoxLength : v ≤ subspaceLength (S.Z.box (P.Δ + 3) (2 * P.Δ + 3)) := by
    refine hInner.trans (mass_le_lift.trans (length_mono ((S.Z.L.lift_le _ hE).trans (S.Z.G.gridSpace_mono ?_))))
    rintro t ⟨ω, ⟨⟨-, hω⟩, -⟩, hd⟩ - β
    have hNear := abs_le.1 (hd β)
    have hInterval := hω β
    constructor <;> linarith
  let V : Finset (Coordinate dep) → S.Z.N.Sub Unit := fun I => S.Z.G.gridSpace {t | ∀ β',
    coordinateWeight p t β' - (if β' ∈ I then (⌈P.N⌉₊ : ℝ) else 0) ∈ Set.Ico (P.Δ + 3) (2 * P.Δ + 3)}
  let c := Real.exp (-(a - 1) ^ 2 / 4) * (3 * v) +
    (gaussianPairs (slotLevel dep) (σ ^ 2)).real {ω | ∃ β', P.R ≤ (ω β').2} + 1 / (2 * σ)
  have short : ∀ I β, β ∉ I →
      subspaceLength (V I ⊓ Sub.comapEnd (S.Z.ν β ^ (p ^ β.1.2 * ⌈P.N⌉₊)) ⊥) ≤ c :=
    fun I β hβ => (block p ι dep n a e σ S I β hβ).trans
      (add_le_add (add_le_add
        (mul_le_mul_of_nonneg_left (hWide I) (Real.exp_pos _).le) le_rfl) le_rfl)
  have chain := (kernel_and_image_of_product V (fun β => S.Z.ν β ^ (p ^ β.1.2 * ⌈P.N⌉₊)) c short
    (fun I β hβ => image_shifted_box_le_insert S.Z.toGradedWittAction _ _ _ I β hβ) _
    (Finset.nodup_toList Finset.univ) ∅ (by simp)).1
  have hKernel : subspaceLength (S.Z.box (P.Δ + 3) (2 * P.Δ + 3) ⊓ S.Z.kernel ⌈P.N⌉₊) ≤
      Fintype.card (Coordinate dep) * c := by
    have hInitial : S.Z.box (P.Δ + 3) (2 * P.Δ + 3) ≤ V ∅ := by
      refine S.Z.G.gridSpace_mono fun t ht _ β' => ?_
      simpa using ht β'
    refine (length_mono (inf_le_inf_right _ hInitial)).trans (chain.trans_eq ?_)
    rw [Finset.length_toList, Finset.card_univ]
  have hx : Real.exp (-(a - 1) ^ 2 / 4) * (6 * Fintype.card (Coordinate dep)) ≤ 1 := by
    calc Real.exp (-(a - 1) ^ 2 / 4) * (6 * Fintype.card (Coordinate dep))
        ≤ Real.exp (-(a - 1) ^ 2 / 4) * Real.exp ((a - 1) ^ 2 / 4) :=
          mul_le_mul_of_nonneg_left S.sizes.tail.2 (Real.exp_pos _).le
      _ = 1 := by rw [← Real.exp_add]; ring_nf; exact Real.exp_zero
  have hb : (0 : ℝ) ≤ Fintype.card (Coordinate dep) := Nat.cast_nonneg _
  have h₁ : (Fintype.card (Coordinate dep) : ℝ) * (Real.exp (-(a - 1) ^ 2 / 4) * (3 * v)) ≤ v / 2 := by
    nlinarith [mul_le_mul_of_nonneg_right hx hv₀]
  have h₂ : (Fintype.card (Coordinate dep) : ℝ) *
      (gaussianPairs (slotLevel dep) (σ ^ 2)).real {ω | ∃ β', P.R ≤ (ω β').2} ≤ Fintype.card (Coordinate dep) * (1 / σ) :=
    mul_le_mul_of_nonneg_left htail hb
  have h₃ : (Fintype.card (Coordinate dep) : ℝ) * c ≤
      v / 2 + 3 / 2 * (Fintype.card (Coordinate dep) : ℝ) / σ := by
    have e₁ : (Fintype.card (Coordinate dep) : ℝ) * (1 / σ) = Fintype.card (Coordinate dep) / σ := by ring
    have e₂ : (Fintype.card (Coordinate dep) : ℝ) * (1 / (2 * σ)) = Fintype.card (Coordinate dep) / σ / 2 := by
      ring
    have e₃ : 3 / 2 * (Fintype.card (Coordinate dep) : ℝ) / σ =
        3 / 2 * (Fintype.card (Coordinate dep) / σ) := by ring
    simp only [c, mul_add]
    linarith
  linarith

end PrimeGeometry.Estimates

end RationalAbcReading.LocalGeometry
