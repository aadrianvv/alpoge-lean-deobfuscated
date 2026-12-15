import RationalAbc.LocalEstimate.RelativeProjectionFactors

/-!
# Extract the coefficient projections

Three laws remain. Opposite choices of weights force equality of slot
degrees. The boundary term from moving a generator through the product
has too much weight to affect a low coefficient. Finally the difference
from the leading product raises total degree, giving a triangular
system and a length bound by induction on the smallest degree.

Reading of Alpöge–Anonymous–Claude, project 11, P.M76710.
The proof from Integration.CoefficientProjections uses the standalone geometry records here.
-/

noncomputable section

namespace RationalAbcReading.LocalGeometry.PrimeGeometry.Estimates

open LinearSystems LinearSystems.ValuedSpace LinearSystems.SubmoduleModel
open LinearSystems.ValuedSpace renaming
  subspaceLength → lengthOf, dim_eq_endo_add_ker → length_image_add_kernel, dim_bot → length_bottom
open LinearSystems.Coordinates.GaussianGrid renaming GridProjections → Grading, coordinatesOverSlots → slotIndices
open LinearSystems.Coordinates.GaussianGrid.GridProjections renaming projectGrid → project, gridSpace → gridRange
open LinearSystems.Coordinates.WittCoordinates (Coordinate indicatorWeight)
open LinearSystems.Coordinates.WittCoordinates renaming WittMultiIndex → Exponent, dualIndexWeight → dualWeight
open PrimeGeometry.Estimates renaming GradedWittAction → Grid
-- The target ProjectionInput is the construction required in P.M57609, line 31.

-- Use the additive group of the operator ring for subtraction in the convolution algebra.
attribute [local instance 2000] AddGroup.toSubNegMonoid AddCommGroup.toAddGroup
  NonUnitalNonAssocRing.toAddCommGroup
set_option maxHeartbeats 1200000

namespace Projection
-- Project 11 · P.M76710 · lines 10–83
-- Apply the product bound to the slot weights and their negatives.
section Projections
variable {p : ℕ} [Fact p.Prime] {ι : Type} [DecidableEq ι] {dep : ι → ℕ}
  (Z : Grid p dep) (h : ℕ)
variable [Fintype ι]

omit [DecidableEq ι] [Fintype ι] in
private theorem weight_neg {V : Type} [AddCommGroup V] (wt : Coordinate dep → V) (a : Exponent dep) :
    Finsupp.weight (fun β => -wt β) a = -Finsupp.weight wt a := by
  simp [Finsupp.weight_apply, Finsupp.sum]

private theorem remainingWeight_neg {V : Type} [AddCommGroup V] (wt : Coordinate dep → V)
    (S : Finset (Coordinate dep)) (t : Coordinate dep → ℕ) :
    remainingWeight (fun β => -wt β) S t = -remainingWeight wt S t := by
  simp [remainingWeight]

omit [Fact p.Prime] [Fintype ι] in
private theorem slotWeight_apply (a : Exponent dep) (l : ι) :
    Finsupp.weight (slotWeight p) a l = dualWeight p (indicatorWeight {l}) a := by
  simp [Finsupp.weight_apply, Finsupp.sum, slotWeight, dualWeight, Finset.sum_apply]

omit [Fact p.Prime] in
private theorem remainingWeight_empty_apply (t : Coordinate dep → ℕ) (l : ι) :
    remainingWeight (slotWeight p) ∅ t l = ∑ β ∈ slotIndices dep {l}, coordinateWeight p t β := by
  simp only [remainingWeight, Finset.compl_empty, Finset.sum_apply, Pi.smul_apply, slotWeight, slotIndices,
    Finset.sum_filter, coordinateWeight, indicatorWeight]
  refine Finset.sum_congr rfl fun β _ => ?_
  split_ifs <;> simp [div_eq_mul_inv]

omit [Fintype ι] in
private theorem correction_slotWeight {β : Coordinate dep} {s : Exponent dep} (hs : s ∈ (Z.r β).support) :
    Finsupp.weight (slotWeight p) s = slotWeight p β := by
  funext l
  rw [slotWeight_apply]
  have hb := (Z.remainder_support β s hs).2
  simp only [dualWeight, Finsupp.weight_apply, Finsupp.sum, Pi.one_apply] at hb ⊢
  rw [slotWeight, div_eq_mul_one_div, ← hb, Finset.mul_sum]
  refine Finset.sum_congr rfl fun γ hγ => ?_
  rw [((Z.remainder_support β s hs).1 γ hγ).1, nsmul_eq_mul, nsmul_eq_mul]
  ring

omit [Fact p.Prime] [Fintype ι] in
private theorem slotWeight_nonneg (β : Coordinate dep) : 0 ≤ slotWeight p β := fun l =>
  div_nonneg (by unfold indicatorWeight; split_ifs <;> norm_num) (by positivity)

omit [Fact p.Prime] [Fintype ι] in
private theorem exponentWeight_nonneg (a : Exponent dep) : 0 ≤ Finsupp.weight (slotWeight p) a :=
  Finset.sum_nonneg fun β _ => nsmul_nonneg (slotWeight_nonneg β) _

omit [Fact p.Prime] in
private theorem remainingWeight_nonneg (S : Finset (Coordinate dep)) (t : Coordinate dep → ℕ) :
    0 ≤ remainingWeight (slotWeight p) S t :=
  Finset.sum_nonneg fun β _ => nsmul_nonneg (slotWeight_nonneg β) _

omit [Fact p.Prime] [Fintype ι] in
private theorem slotWeight_le_total (a : Exponent dep) (l : ι) : dualWeight p (indicatorWeight {l}) a ≤ dualWeight p 1 a := by
  simp only [dualWeight, Finsupp.weight_apply, Finsupp.sum, nsmul_eq_mul]
  refine Finset.sum_le_sum fun β _ => ?_
  gcongr
  unfold indicatorWeight; split_ifs <;> simp

private theorem coefficient_degree (a : Exponent dep) (t : Coordinate dep → ℕ)
    (hne : (projectionPolynomial Z h).coeff a * Z.G.π t ≠ 0) (l : ι) :
    dualWeight p (indicatorWeight {l}) a = ∑ β ∈ slotIndices dep {l}, coordinateWeight p t β := by
  obtain ⟨t', ht'⟩ : ∃ t', Z.G.π t' * (projectionPolynomial Z h).coeff a * Z.G.π t ≠ 0 := by
    by_contra hNoBlock
    exact hne (column_zero_of_blocks Z.G fun t' => not_not.1 fun h' => hNoBlock ⟨t', h'⟩)
  have h₁ := projectionPolynomial_bound Z h (slotWeight p)
    (fun β s hs => (correction_slotWeight Z hs).ge) a t t' ht'
  have h₂ := projectionPolynomial_bound Z h (fun β => -slotWeight p β)
    (fun β s hs => by rw [weight_neg, correction_slotWeight Z hs]) a t t' ht'
  rw [remainingWeight_univ, add_zero, add_zero] at h₁ h₂
  rw [remainingWeight_neg, weight_neg, neg_le_neg_iff] at h₂
  rw [← slotWeight_apply, ← remainingWeight_empty_apply]
  exact congrFun (le_antisymm h₂ h₁) l

-- Project 11 · P.M76710 · lines 85–170
-- Split at the chosen coordinate. The error starts at cutoff plus one.
private theorem coefficient_linear (β : Coordinate dep) (a : Exponent dep) (ha : dualWeight p 1 a ≤ h) :
    (projectionPolynomial Z h).coeff a * Z.ϱ (MvPolynomial.X β) =
      if a β = 0 then 0 else (projectionPolynomial Z h).coeff (a - Finsupp.single β 1) := by
  classical
  obtain ⟨l₁, l₂, hL⟩ := List.append_of_mem (mem_levelOrder β)
  have hnd : (l₁ ++ β :: l₂).Nodup := hL ▸ levelOrder_nodup
  have hSorted : (l₁ ++ β :: l₂).Pairwise fun a b => a.1.2 ≤ b.1.2 := hL ▸ levelOrder_sorted
  have hNodup := (List.perm_middle.nodup_iff).1 hnd
  rw [List.nodup_cons, List.mem_append, not_or] at hNodup
  have hdisj := List.disjoint_of_nodup_append hNodup.2
  have hl₂ : l₂.Nodup := hNodup.2.sublist (List.sublist_append_right l₁ l₂)
  rw [List.pairwise_append, List.pairwise_cons] at hSorted
  have hPrefix : ∀ j ∈ l₁, j.1.2 ≤ β.1.2 := fun j hj => hSorted.2.2 j hj β (by simp)
  set T := cutoff p h β
  set F := factor Z h
  have hcomm : Commute (orderedProduct Z F l₁) (constantOperator Z (Z.ϱ (MvPolynomial.X β))) :=
    orderedProduct_commutes Z _ _ l₁ fun j hj =>
      factor_commutes_later_generator Z h (fun e => hNodup.1.1 (e ▸ hj)) (hPrefix j hj)
  have hIdentity : projectionPolynomial Z h * constantOperator Z (Z.ϱ (MvPolynomial.X β)) =
      formalVariable Z β * projectionPolynomial Z h - orderedProduct Z F l₂ *
        ((formalVariable Z β - constantOperator Z (correction Z β)) ^ (T + 1) *
          (constantOperator Z (slice Z β T) * orderedProduct Z F l₁)) := by
    have hSplit : projectionPolynomial Z h = orderedProduct Z F l₂ * F β * orderedProduct Z F l₁ := by
      rw [projectionPolynomial, hL, orderedProduct_append]; rfl
    rw [hSplit, mul_assoc, hcomm.eq, ← mul_assoc, mul_assoc (orderedProduct Z F l₂), factor_mul_generator,
      mul_sub, sub_mul, ← mul_assoc (orderedProduct Z F l₂) (formalVariable Z β),
      ← (formalVariable_commutes Z β _).eq]
    simp only [mul_assoc]
    rfl
  have hE : (orderedProduct Z F l₂ * ((formalVariable Z β - constantOperator Z (correction Z β)) ^ (T + 1) *
      (constantOperator Z (slice Z β T) * orderedProduct Z F l₁))).coeff a = 0 := by
    refine zero_of_blocks Z.G fun t t' => not_not.1 fun hne => ?_
    set S' := insert β l₁.toFinset
    have hPrefixSet : ∀ γ ∈ l₁.toFinset, γ.1.2 ≤ β.1.2 := fun γ hγ => hPrefix γ (by simpa using hγ)
    have hd := fun s hs => correction_avoids_processed Z hPrefixSet (β := β) (s := s) hs
    have hA := (formalVariable_bound Z (slotWeight p) β S').sub
      (correction_bound Z (slotWeight p) hd fun s hs => (correction_slotWeight Z hs).ge)
    have hG := weightBound_of_nonneg (G := Z.G) (exponentWeight_nonneg (p := p))
      (remainingWeight_nonneg (p := p) S') (constantOperator Z (slice Z β T) * orderedProduct Z F l₁)
    have hL₂ := orderedProduct_bound Z (slotWeight p) F
      (fun γ _ hγ hS => factor_bound Z h _ (fun s hs => (correction_slotWeight Z hs).ge)
        hγ hS) l₂ S' hl₂
      (fun γ hγ hmem => by
        rcases Finset.mem_insert.1 hmem with rfl | hmem
        exacts [hNodup.1.2 hγ, hdisj (by simpa using hmem) hγ])
      hSorted.2.1.2 (fun γ hγ b hb => by
        rcases Finset.mem_insert.1 hγ with rfl | hγ
        exacts [hSorted.2.1.1 b hb, hSorted.2.2 γ (by simpa using hγ) b (by simp [hb])])
    have key := (hL₂.mul ((hA.pow (T + 1)).mul hG)) a t t' hne
    have hU : S' ∪ l₂.toFinset = Finset.univ := by
      ext γ
      have := mem_levelOrder γ
      rw [hL] at this
      simp only [List.mem_append, List.mem_cons] at this
      simp only [S', Finset.mem_union, Finset.mem_insert, List.mem_toFinset, Finset.mem_univ,
        iff_true]
      tauto
    rw [hU, remainingWeight_univ] at key
    simp only [zero_add, add_zero] at key
    have hl := key β.1.1
    rw [Pi.smul_apply, slotWeight_apply, slotWeight] at hl
    have hk : (0 : ℝ) < (p : ℝ) ^ β.1.2 :=
      pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) _
    have hExcess : ((T + 1) • (indicatorWeight {β.1.1} β.1.1 / (p : ℝ) ^ β.1.2) : ℝ) =
        h + 1 / (p : ℝ) ^ β.1.2 := by
      simp only [T, cutoff, indicatorWeight, Finset.mem_singleton, ite_true, nsmul_eq_mul]
      push_cast
      field_simp
    rw [hExcess] at hl
    have := (slotWeight_le_total a β.1.1).trans ha
    have : (0 : ℝ) < 1 / (p : ℝ) ^ β.1.2 := by positivity
    linarith
  have hc := congrArg (fun F => AddMonoidAlgebra.coeff F a) hIdentity
  simp only [AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply, hE, sub_zero] at hc
  rw [constantOperator_apply, AddMonoidAlgebra.coeff_mul_single_zero] at hc
  rw [hc, formalVariable]
  split_ifs with hZero
  · exact AddMonoidAlgebra.coeff_single_mul_of_forall_add_ne _ _ fun d hd => by
      have := congrArg (fun f => f β) hd
      simp [hZero] at this
  · have hle : Finsupp.single β 1 ≤ a :=
      Finsupp.single_le_iff.2 (Nat.one_le_iff_ne_zero.2 hZero)
    rw [AddMonoidAlgebra.coeff_single_mul_eq_mul_coeff (a - Finsupp.single β 1), one_mul]
    intro m' _
    rw [eq_tsub_iff_add_eq_of_le hle, add_comm]

omit [Fintype ι] in
-- Project 11 · P.M76710 · lines 172–205
-- Every correction moves to a strictly higher level, so it has degree at least two.
private theorem correction_degree_ge_two {β : Coordinate dep} {s : Exponent dep} (hs : s ∈ (Z.r β).support) :
    (1 : ℝ) + 1 ≤ Finsupp.weight (fun _ : Coordinate dep => (1 : ℝ)) s := by
  have hp : (2 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).two_le
  have hk : (0 : ℝ) < (p : ℝ) ^ β.1.2 := pow_pos (by linarith) _
  have hle : dualWeight p 1 s ≤
      Finsupp.weight (fun _ : Coordinate dep => (1 : ℝ)) s / (p : ℝ) ^ (β.1.2 + 1) := by
    simp only [dualWeight, Finsupp.weight_apply, Finsupp.sum, Finset.sum_div, Pi.one_apply,
      nsmul_eq_mul, mul_one]
    refine Finset.sum_le_sum fun γ hγ => ?_
    rw [mul_one_div]
    exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity)
      (pow_le_pow_right₀ (by linarith) (level_lt_of_correction Z hs hγ))
  rw [(Z.remainder_support β s hs).2, pow_succ, div_le_div_iff₀ hk (by positivity)] at hle
  nlinarith [mul_le_mul_of_nonneg_right hp hk.le]

private theorem remainingWeight_one (t : Coordinate dep → ℕ) :
    remainingWeight (fun _ : Coordinate dep => (1 : ℝ)) ∅ t = ∑ β, (t β : ℝ) := by
  simp [remainingWeight]

private theorem difference_raises_degree :
    WeightBound Z.G (fun _ : Coordinate dep => (1 : ℝ)) (remainingWeight (fun _ => (1 : ℝ)) ∅)
      (remainingWeight (fun _ => (1 : ℝ)) Finset.univ)
      (projectionPolynomial Z h - orderedProduct Z (leadingFactor Z h) (levelOrder dep)) 1 := by
  have h₁ : ∀ β, ∀ s ∈ (Z.r β).support,
      (1 : ℝ) ≤ Finsupp.weight (fun _ : Coordinate dep => (1 : ℝ)) s :=
    fun β s hs => le_trans (by norm_num) (correction_degree_ge_two Z hs)
  have := orderedProduct_difference_bound Z (fun _ => (1 : ℝ)) (factor Z h) (leadingFactor Z h)
    (fun β _ hβ hS => factor_bound Z h _ (h₁ β) hβ hS)
    (fun β _ hβ _ => leadingFactor_bound Z h _ β hβ)
    (fun β _ hβ hS => factor_difference_bound Z h _ zero_le_one
      (fun s hs => correction_degree_ge_two Z hs) hβ hS)
    (levelOrder dep) ∅ levelOrder_nodup (by simp) levelOrder_sorted (by simp)
  rwa [Finset.empty_union, levelOrder_toFinset] at this

omit [DecidableEq ι] in
-- Project 11 · P.M76710 · lines 207–246
-- At or below the input degree, only the diagonal term can survive.
private theorem exponentSum_levelOrder (u : Coordinate dep → ℕ) :
    exponentSum (levelOrder dep) u = Finsupp.equivFunOnFinite.symm u := by
  classical
  rw [exponentSum, ← List.sum_toFinset _ levelOrder_nodup, levelOrder_toFinset,
    Finsupp.equivFunOnFinite_symm_eq_sum]

private theorem coefficient_triangular {a u : Coordinate dep → ℕ} (hu : ∀ β, u β ≤ cutoff p h β)
    (hau : ∑ β, a β ≤ ∑ β, u β) :
    (projectionPolynomial Z h).coeff (Finsupp.equivFunOnFinite.symm a) * Z.G.π u =
      if a = u then stepProduct Z (levelOrder dep) (fun β => cutoff p h β - u β) * Z.G.π u
      else 0 := by
  classical
  have hD : (projectionPolynomial Z h - orderedProduct Z (leadingFactor Z h) (levelOrder dep)).coeff
      (Finsupp.equivFunOnFinite.symm a) * Z.G.π u = 0 := by
    refine column_zero_of_blocks Z.G fun t' => not_not.1 fun hne => ?_
    have key := difference_raises_degree Z h _ u t' hne
    rw [remainingWeight_univ, add_zero, Finsupp.weight_eq_sum, remainingWeight_one] at key
    simp only [Finsupp.coe_equivFunOnFinite_symm, nsmul_eq_mul, mul_one] at key
    have : (∑ β, (a β : ℝ)) ≤ ∑ β, (u β : ℝ) := by exact_mod_cast hau
    linarith
  rw [← add_sub_cancel (orderedProduct Z (leadingFactor Z h) (levelOrder dep)) (projectionPolynomial Z h),
    AddMonoidAlgebra.coeff_add, Finsupp.add_apply, add_mul, hD, add_zero,
    ← AddMonoidAlgebra.coeff_mul_single_zero, ← constantOperator_apply,
    leadingProduct_mul_atom Z h u _ levelOrder_nodup, ite_eq_left (fun β _ => hu β),
    constantOperator_apply, AddMonoidAlgebra.single_mul_single, add_zero, AddMonoidAlgebra.coeff_single,
    Finsupp.single_apply, exponentSum_levelOrder]
  by_cases hua : a = u
  · subst hua; simp
  · rw [ite_eq_right (fun e => hua (Finsupp.equivFunOnFinite.symm.injective e).symm),
      ite_eq_right hua]

private theorem kernel_eq_step_kernel :
    Z.kernel h = Sub.comapEnd (stepProduct Z (levelOrder dep) (cutoff p h)) ⊥ := by
  rw [stepProduct_perm Z levelOrder_perm]; rfl

private theorem kernel_graded : Z.G.IsGridStable (Z.kernel h) := by
  obtain ⟨δ, hδ⟩ := stepProduct_shifts Z (levelOrder dep) (cutoff p h)
  rw [kernel_eq_step_kernel]
  exact Z.G.stable_kernel_of_shift (φ := fun i => i + δ) hδ

-- Project 11 · P.M76710 · lines 247–312
-- Peel off a grid point of minimal degree and split the length by its projection.
omit [DecidableEq ι] [Fintype ι] in
private theorem coordinate_le_cutoff {t : Coordinate dep → ℕ} (ht : ∀ β, coordinateWeight p t β ≤ h) (β : Coordinate dep) :
    t β ≤ cutoff p h β := by
  have hk : (0 : ℝ) < (p : ℝ) ^ β.1.2 := pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) _
  have := ht β
  rw [coordinateWeight, div_le_iff₀ hk] at this
  rw [cutoff]
  exact_mod_cast (by linarith : (t β : ℝ) ≤ (p : ℝ) ^ β.1.2 * h)

private theorem length_bound_finset (F : Finset (Coordinate dep → ℕ)) :
    (∀ t ∈ F, ∀ β, t β ≤ cutoff p h β) → ∀ S : Z.N.Sub Unit, S ≤ gridRange Z.G ↑F →
    (∀ t ∈ F, S.mapEnd ((projectionPolynomial Z h).coeff (Finsupp.equivFunOnFinite.symm t)) = ⊥) →
    lengthOf S ≤ ∑ t ∈ F, lengthOf (Z.kernel h ⊓ gridRange Z.G {t}) := by
  classical
  refine Finset.induction_on_min_value (fun t => ∑ β, t β) F ?_ ?_
  · intro _ S hS _
    rw [Finset.coe_empty, Z.G.gridSpace_empty, le_bot_iff] at hS
    rw [hS, length_bottom, Finset.sum_empty]
  intro a s ha hMin ih hBox S hS hKilled
  set x := (projectionPolynomial Z h).coeff (Finsupp.equivFunOnFinite.symm a)
  have hInsert : project Z.G ↑(insert a s) = Z.G.π a + project Z.G ↑s := by
    rw [Finset.coe_insert, Set.insert_eq, Z.G.projectGrid_union (by simpa using ha), Z.G.projectGrid_singleton]
  have hxs : x * project Z.G ↑s = 0 := by
    rw [project_finset, Finset.mul_sum]
    refine Finset.sum_eq_zero fun u hu => ?_
    rw [coefficient_triangular Z h (hBox u (Finset.mem_insert_of_mem hu)) (hMin u hu),
      ite_eq_right fun (e : a = u) => ha (e ▸ hu)]
  have hxa : x * Z.G.π a =
      stepProduct Z (levelOrder dep) (fun β => cutoff p h β - a β) * Z.G.π a := by
    rw [coefficient_triangular Z h (hBox a (Finset.mem_insert_self a s)) le_rfl, ite_eq_left rfl]
  have hsplit : stepProduct Z (levelOrder dep) (cutoff p h) = stepProduct Z (levelOrder dep) a *
      stepProduct Z (levelOrder dep) (fun β => cutoff p h β - a β) := by
    rw [← stepProduct_add]
    congr 1
    funext β
    simp [Nat.add_sub_cancel' (hBox a (Finset.mem_insert_self a s) β)]
  have hFactor : stepProduct Z (levelOrder dep) (cutoff p h) * Z.G.π a =
      stepProduct Z (levelOrder dep) a * (x * project Z.G ↑(insert a s)) := by
    rw [hInsert, mul_add, hxs, add_zero, hxa, hsplit, mul_assoc]
  have hfix : ∀ y ∈ S.1, ∀ i, (project Z.G ↑(insert a s)).1 (y i) = y i :=
    fun y hy => (mem_range_iff_fixed Z.G).1 (hS hy)
  have hZeroOnS : ∀ y ∈ S.1, ∀ i, x.1 (y i) = 0 := fun y hy i => by
    have hmem : (fun i => x.1 (y i)) ∈ (S.mapEnd x).1 := ⟨y, hy, rfl⟩
    rw [hKilled a (Finset.mem_insert_self a s), mem_bottom_iff_zero] at hmem
    exact congrFun hmem i
  rw [Finset.sum_insert ha, length_image_add_kernel (Z.G.π a) S]
  refine add_le_add (length_strictMono.monotone (le_inf ?_ ?_))
    (ih (fun t ht => hBox t (Finset.mem_insert_of_mem ht)) _ ?_ ?_)
  · rintro _ ⟨y, hy, rfl⟩
    rw [kernel_eq_step_kernel, Sub.mem_comapEnd, mem_bottom_iff_zero]
    funext i
    change (stepProduct Z (levelOrder dep) (cutoff p h)).1 ((Z.G.π a).1 (y i)) = 0
    rw [← mul_apply, hFactor, mul_apply, mul_apply, hfix y hy i, hZeroOnS y hy i, map_zero]
  · rw [gridRange, Z.G.projectGrid_singleton]
    exact (Sub.gc_mapEnd_comapEnd _).monotone_l le_top
  · rintro y ⟨hyS, hyk⟩
    rw [mem_range_iff_fixed]
    intro i
    have h₁ := hfix y hyS i
    have h₂ : (Z.G.π a).1 (y i) = 0 := congrFun (mem_bottom_iff_zero.1 (Sub.mem_comapEnd.1 hyk)) i
    rw [hInsert] at h₁
    change (Z.G.π a).1 (y i) + (project Z.G ↑s).1 (y i) = y i at h₁
    rwa [h₂, zero_add] at h₁
  · intro t ht
    exact le_bot_iff.1 (((Sub.gc_mapEnd_comapEnd _).monotone_l inf_le_left).trans
      (hKilled t (Finset.mem_insert_of_mem ht)).le)

-- Project 11 · P.M76710 · lines 314–333
-- The box bound makes the relevant set finite. Sum the lengths inside the graded kernel.
private theorem coefficient_short (H : Set (Coordinate dep → ℕ)) (S : Z.N.Sub Unit)
    (hH : ∀ t ∈ H, ∀ β, coordinateWeight p t β ≤ h) (hS : S ≤ gridRange Z.G H)
    (hKilled : ∀ t ∈ H, S.mapEnd ((projectionPolynomial Z h).coeff (Finsupp.equivFunOnFinite.symm t)) = ⊥) :
    lengthOf S ≤ lengthOf (gridRange Z.G H ⊓ Z.kernel h) := by
  classical
  set F := (Fintype.piFinset fun β => Finset.range (cutoff p h β + 1)).filter (· ∈ H)
  have hF : (↑F : Set (Coordinate dep → ℕ)) = H := by
    ext t
    simp only [F, Finset.coe_filter, Fintype.mem_piFinset, Finset.mem_range, Set.mem_ofPred_eq]
    exact ⟨fun h' => h'.2, fun ht => ⟨fun β => Nat.lt_succ_of_le (coordinate_le_cutoff h (hH t ht) β), ht⟩⟩
  have hBox : ∀ t ∈ F, ∀ β, t β ≤ cutoff p h β := fun t ht β =>
    Nat.lt_succ_iff.1 (Finset.mem_range.1 (Fintype.mem_piFinset.1 (Finset.mem_filter.1 ht).1 β))
  rw [← hF] at hS hKilled ⊢
  have hU : (⋃ t ∈ F, ({t} : Set (Coordinate dep → ℕ))) = ↑F := by ext; simp
  calc lengthOf S ≤ ∑ t ∈ F, lengthOf (Z.kernel h ⊓ gridRange Z.G {t}) := length_bound_finset Z h F hBox S hS hKilled
    _ = lengthOf (Z.kernel h ⊓ gridRange Z.G ↑F) := by
      rw [← hU, (kernel_graded Z h).length_inf_gridSpace_biUnion F (fun t => {t})
        (fun a _ b _ hab => Set.disjoint_singleton.2 hab)]
    _ = lengthOf (gridRange Z.G ↑F ⊓ Z.kernel h) := by rw [inf_comm]
end Projections

end Projection

open Projection

-- Project 11 · P.M76710 · lines 335–339
-- Package the three laws in the original projection record.
theorem constructCoefficientProjections : ProjectionInput := fun _ _ _ _ _ _ Z h =>
  ⟨{ π := (projectionPolynomial Z h).coeff
     degree := coefficient_degree Z h
     linear := coefficient_linear Z h
     short := coefficient_short Z h }⟩

end RationalAbcReading.LocalGeometry.PrimeGeometry.Estimates
