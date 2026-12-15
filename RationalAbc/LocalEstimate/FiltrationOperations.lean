import RationalAbc.LocalEstimate.FiltrationCone

/-!
# Operations on real lattice filtrations

P.M79233 recovers the sum from its order property. For any a and b,
the meet of the two steps at a and b lies below the sum's step at a + b.
Conversely, a filtration satisfying all these bounds dominates the sum.

A monotone change of the real levels with at most linear growth pushes
forward the distribution. For comparable filtrations, equality of the
first moments forces equality of the filtrations. This turns the order
bound for two changes of the same levels into a sum identity. The result
also allows a third summand on the right. No associativity of arbitrary
cone sums is used.

P.M72803 passes inequalities to limits on a dense set of levels and then
uses left continuity. P.M06609 measures truncation by the squared tail
of the levels and bounds discretization error by the mesh times the
square root of the total lattice value.

P.M99878 identifies the geometric sum (twice the midpoint) with this
order-theoretic sum and transfers the formulas to cone notation.
-/

noncomputable section
namespace RationalAbcReading.LocalGeometry
open RationalAbcReading.Lifts

-- Project 11 · P.M79233
section
open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
namespace LinearSystems
namespace LatticeFiltration.ConeConstruction
variable {L : Type*} [CompleteValuedLattice L]

theorem inf_le_sum_step (x y : LatticeFiltration L) (a b : ℝ) : x.step a ⊓ y.step b ≤ (sumFiltration x y).step (a + b) := by
  rw [step_sum]
  exact le_iInf₂ fun c hc => le_iSup_of_le a (inf_le_inf_left _ (y.anti (by linarith [mem_Iio.1 hc])))

theorem sum_le_of_steps {x y z : LatticeFiltration L} (h : ∀ a b, x.step a ⊓ y.step b ≤ z.step (a + b)) : sumFiltration x y ≤ z := fun c => by
  rw [step_sum, z.left c]
  refine iInf₂_mono fun c' _ => iSup_le fun a => ?_
  simpa using h a (c' - a)

theorem sum_mono {x x' y y' : LatticeFiltration L} (h : x ≤ x') (h' : y ≤ y') : sumFiltration x y ≤ sumFiltration x' y' :=
  sum_le_of_steps fun a b => (inf_le_inf (h a) (h' b)).trans (inf_le_sum_step x' y' a b)

theorem sum_const (x : LatticeFiltration L) (c : ℝ) : sumFiltration x (const c) = x.translate c := by
  refine le_antisymm (sum_le_of_steps fun a b => ?_) fun a => ?_
  · rcases le_or_gt b c with h | h
    · exact inf_le_left.trans (x.anti (by linarith))
    · rw [step_const_of_lt h, inf_bot_eq]; exact bot_le
  · have := inf_le_sum_step x (const c) (a - c) c
    rwa [step_const_of_le le_rfl, inf_top_eq, sub_add_cancel] at this

theorem sum_shift_le (x y : LatticeFiltration L) (c : ℝ) : sumFiltration (x.translate c) y ≤ (sumFiltration x y).translate c :=
  sum_le_of_steps fun a b => by
    rw [step_translate, step_translate, ← sub_add_eq_add_sub]
    exact inf_le_sum_step x y (a - c) b

theorem sum_shift (x y : LatticeFiltration L) (c : ℝ) : sumFiltration (x.translate c) y = (sumFiltration x y).translate c := by
  refine le_antisymm (sum_shift_le x y c) fun a => ?_
  have := sum_shift_le (x.translate c) y (-c) (a - c)
  rwa [translate_translate, add_neg_cancel, translate_zero, step_translate, sub_neg_eq_add, sub_add_cancel] at this

section Comp
variable {φ : ℝ → ℝ} (h : MonotoneLinearGrowth φ) (x : LatticeFiltration L) {a : ℝ}

theorem step_le_comp_of_le {b : ℝ} (hb : a ≤ φ b) : x.step b ≤ (comp φ h x).step a :=
  le_iSup₂ (f := fun b (_ : b ∈ {b | a ≤ φ b}) => x.step b) b hb

theorem step_comp_of_iff {c : ℝ} (hc : ∀ b, a ≤ φ b ↔ c ≤ b) : (comp φ h x).step a = x.step c :=
  le_antisymm (iSup₂_le fun b hb => x.anti ((hc b).1 hb)) (step_le_comp_of_le h x ((hc c).2 le_rfl))

theorem step_comp_top (ha : ∀ b, a ≤ φ b) : (comp φ h x).step a = ⊤ :=
  top_le_iff.1 (x.top ▸ iSup_le fun b => step_le_comp_of_le h x (ha b))

theorem step_comp_bot (ha : ∀ b, φ b < a) : (comp φ h x).step a = ⊥ :=
  le_bot_iff.1 (iSup₂_le fun b hb => absurd hb (ha b).not_ge)

theorem step_comp_inf_le {S T : L} (hS : ∀ b, a ≤ φ b → x.step b ⊓ S ≤ T) : (comp φ h x).step a ⊓ S ≤ T := by
  rw [step_comp, iSup_subtype']
  rcases isEmpty_or_nonempty {b // b ∈ {b | a ≤ φ b}} with he | nonemptyPreimage
  · simp
  · have dir : Directed (· ≤ ·) fun b : {b // b ∈ {b | a ≤ φ b}} => x.step b :=
      (x.anti.comp_monotone (Subtype.mono_coe _)).directed_le
    rw [inf_comm, CompleteValuedLattice.inf_iSup_directed dir]
    exact iSup_le fun b => (inf_comm S _).trans_le (hS b b.2)

end Comp

theorem comp_id (h : MonotoneLinearGrowth id) (x : LatticeFiltration L) : comp id h x = x := by
  ext a; exact step_comp_of_iff h x fun _ => Iff.rfl

theorem scale_eq_comp (t : ℝ≥0) (h : MonotoneLinearGrowth fun a => t * a) (x : LatticeFiltration L) : scale t x = comp _ h x := by
  ext a
  rcases eq_or_ne t 0 with rfl | ht
  · rw [step_scale, ite_eq_left rfl]
    rcases le_or_gt a 0 with ha | ha
    · rw [step_const_of_le ha, step_comp_top h x fun b => by simpa using ha]
    · rw [step_const_of_lt ha, step_comp_bot h x fun b => by simpa using ha]
  · have pos : (0 : ℝ) < t := NNReal.coe_pos.2 (pos_iff_ne_zero.2 ht)
    rw [step_scale_of_ne_zero ht, step_comp_of_iff h x fun b => (div_le_iff₀' pos).symm]

theorem truncate_eq_comp (A : ℝ≥0) (h : MonotoneLinearGrowth fun a => max (-A) (min A a)) (x : LatticeFiltration L) : truncate A x = comp _ h x := by
  ext a
  rw [step_truncate]
  split_ifs with h₁ h₂
  · rw [step_comp_top h x fun b => h₁.trans (le_max_left _ _)]
  · rw [step_comp_of_iff h x (c := a) fun b => by simp [h₁, h₂]]
  · rw [step_comp_bot h x fun b =>
      max_lt (not_le.1 h₁) ((min_le_left _ _).trans_lt (not_le.1 h₂))]

theorem discretize_eq_comp {δ θ : ℝ} (hδ : 0 < δ) (h : MonotoneLinearGrowth fun a => θ + δ * ⌊(a - θ) / δ⌋) (x : LatticeFiltration L) :
    discretize δ θ hδ x = comp _ h x := by
  ext a
  rw [step_discretize, step_comp_of_iff h x fun b => ?_]
  rw [← sub_le_iff_le_add', ← div_le_iff₀' hδ, ← Int.ceil_le, Int.le_floor, le_div_iff₀' hδ, le_sub_iff_add_le']

theorem ae_le_shift {x y : LatticeFiltration L} {δ : ℝ} (h : x ≤ y.translate δ) : ∀ᵐ p ∂jointMeasure x y, p.1 ≤ p.2 + δ := by
  have null : ∀ a : ℚ, ∀ᵐ p ∂jointMeasure x y, p ∉ Ici (a : ℝ) ×ˢ univ \ Ici (a : ℝ) ×ˢ Ici (a - δ) := fun a => by
    refine measure_eq_zero_iff_ae_notMem.1 ((measureReal_eq_zero_iff).1 ?_)
    rw [measureReal_sdiff (prod_mono le_rfl (subset_univ _)) (measurableSet_Ici.prod measurableSet_Ici),
      jointMeasure_Ici_prod_univ, jointMeasure_Ici_prod_Ici, ← step_translate, inf_eq_left.2 (h a), sub_self]
  filter_upwards [ae_all_iff.2 null] with p hp
  by_contra hlt
  obtain ⟨a, h₂, h₁⟩ := exists_rat_btwn (not_le.1 hlt)
  exact hp a ⟨⟨h₁.le, mem_univ _⟩, fun hmem => h₂.not_ge (sub_le_iff_le_add.1 hmem.2)⟩

theorem integrable_fst (x y : LatticeFiltration L) : Integrable (fun p : ℝ × ℝ => p.1) (jointMeasure x y) :=
  (memLp_fst_jointMeasure x y).integrable one_le_two

theorem integrable_snd (x y : LatticeFiltration L) : Integrable (fun p : ℝ × ℝ => p.2) (jointMeasure x y) :=
  (memLp_snd_jointMeasure x y).integrable one_le_two

theorem firstMoment_eq_integral_fst (x y : LatticeFiltration L) : x.firstMoment = ∫ p, p.1 ∂jointMeasure x y := by
  rw [firstMoment, ← map_fst_jointMeasure x y, integral_map measurable_fst.aemeasurable (by fun_prop)]

theorem firstMoment_eq_integral_snd (x y : LatticeFiltration L) : y.firstMoment = ∫ p, p.2 ∂jointMeasure x y := by
  rw [firstMoment, ← map_snd_jointMeasure x y, integral_map measurable_snd.aemeasurable (by fun_prop)]

theorem eq_of_le_of_firstMoment_ge {x y : LatticeFiltration L} (h : x ≤ y) (hm : y.firstMoment ≤ x.firstMoment) : x = y := by
  have le : ∀ᵐ p ∂jointMeasure x y, p.1 ≤ p.2 := by
    simpa using ae_le_shift (δ := 0) (by rwa [translate_zero])
  have eq : (fun p : ℝ × ℝ => p.1) =ᵐ[jointMeasure x y] fun p => p.2 := by
    rw [← integral_eq_iff_of_ae_le (integrable_fst x y) (integrable_snd x y) le]
    refine le_antisymm (integral_mono_ae (integrable_fst x y) (integrable_snd x y) le) ?_
    rwa [← firstMoment_eq_integral_fst, ← firstMoment_eq_integral_snd]
  have hDistribution : x.distribution = y.distribution := by
    rw [← map_fst_jointMeasure x y, ← map_snd_jointMeasure x y]
    exact Measure.map_congr eq
  ext a
  exact ValuedLattice.eq_of_le_of_val_le (h a) (by rw [← distribution_Ici, ← distribution_Ici, hDistribution])

-- Integrate the coordinate sum against the joint measure.
theorem firstMoment_sum (x y : LatticeFiltration L) : (sumFiltration x y).firstMoment = x.firstMoment + y.firstMoment := by
  rw [firstMoment, distribution_sum, integral_map (by fun_prop) (by fun_prop),
    integral_add (integrable_fst x y) (integrable_snd x y), ← firstMoment_eq_integral_fst, ← firstMoment_eq_integral_snd]

theorem distribution_comp {φ : ℝ → ℝ} (h : MonotoneLinearGrowth φ) (x : LatticeFiltration L) : (comp φ h x).distribution = x.distribution.map φ := by
  have m := h.mono.measurable
  rw [distribution, jointMeasure_comp, distribution, Measure.map_map measurable_fst (by fun_prop), Measure.map_map m measurable_fst]
  rfl

theorem integrable_of_linearGrowth {φ : ℝ → ℝ} (h : MonotoneLinearGrowth φ) (x : LatticeFiltration L) : Integrable φ x.distribution := by
  have := (memLp_two_id (comp φ h x)).integrable one_le_two
  rw [distribution_comp] at this
  exact this.comp_measurable h.mono.measurable

theorem firstMoment_comp {φ : ℝ → ℝ} (h : MonotoneLinearGrowth φ) (x : LatticeFiltration L) : (comp φ h x).firstMoment = ∫ a, φ a ∂x.distribution := by
  rw [firstMoment, distribution_comp, integral_map h.mono.measurable.aemeasurable (by fun_prop)]

theorem sum_comp_sum_comp (φ ψ : ℝ → ℝ) (hφ : MonotoneLinearGrowth φ) (hψ : MonotoneLinearGrowth ψ) (h : MonotoneLinearGrowth (φ + ψ)) (V x : LatticeFiltration L) :
    sumFiltration (comp φ hφ V) (sumFiltration (comp ψ hψ V) x) = sumFiltration (comp (φ + ψ) h V) x := by
  refine (eq_of_le_of_firstMoment_ge (sum_le_of_steps fun u v => step_comp_inf_le h V fun b hb => ?_) (le_of_eq ?_)).symm
  · calc V.step b ⊓ x.step v = V.step b ⊓ (V.step b ⊓ x.step v) := by rw [← inf_assoc, inf_idem]
      _ ≤ (comp φ hφ V).step (φ b) ⊓ ((comp ψ hψ V).step (ψ b) ⊓ x.step v) :=
        inf_le_inf (step_le_comp_of_le hφ V le_rfl) (inf_le_inf_right _ (step_le_comp_of_le  hψ V le_rfl))
      _ ≤ (comp φ hφ V).step (φ b) ⊓ (sumFiltration (comp ψ hψ V) x).step (ψ b + v) := inf_le_inf_left _ (inf_le_sum_step ..)
      _ ≤ (sumFiltration (comp φ hφ V) (sumFiltration (comp ψ hψ V) x)).step (φ b + (ψ b + v)) := inf_le_sum_step ..
      _ ≤ (sumFiltration (comp φ hφ V) (sumFiltration (comp ψ hψ V) x)).step (u + v) :=
        LatticeFiltration.anti _ (by rw [Pi.add_apply] at hb; linarith)
  · simp only [firstMoment_sum, firstMoment_comp, Pi.add_apply]
    rw [integral_add (integrable_of_linearGrowth hφ V) (integrable_of_linearGrowth hψ V), add_assoc]

theorem sum_comp_comp (φ ψ : ℝ → ℝ) (hφ : MonotoneLinearGrowth φ) (hψ : MonotoneLinearGrowth ψ) (h : MonotoneLinearGrowth (φ + ψ)) (x : LatticeFiltration L) :
    sumFiltration (comp φ hφ x) (comp ψ hψ x) = comp (φ + ψ) h x := by
  simpa only [sum_const, translate_zero] using sum_comp_sum_comp φ ψ hφ hψ h x (const 0)

end LatticeFiltration.ConeConstruction
end LinearSystems
end

-- Project 11 · P.M72803
section
open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
namespace LinearSystems
namespace LatticeFiltration.ConeConstruction
variable {L : Type*} [CompleteValuedLattice L]
open ValuedLattice

theorem approximate_step_of_dense (x : LatticeFiltration L) {D : Set ℝ} (hD : Dense D) (a : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ b ∈ D, latticeDistance (x.step a) (x.step b) < ε := by
  have dir : Directed (· ≥ ·) fun b : Iio a => x.step b := (x.anti.comp_monotone (Subtype.mono_coe _)).directed_ge
  have hGreatestLowerBound := CompleteValuedLattice.isGLB_val_iInf dir
  rw [show ⨅ b : Iio a, x.step b = x.step a from ((x.left a).trans iInf_subtype').symm] at hGreatestLowerBound
  obtain ⟨_, ⟨b₀, rfl⟩, -, h₀⟩ := hGreatestLowerBound.exists_between (lt_add_of_pos_right _ hε)
  obtain ⟨b, hb, h₁, h₂⟩ := hD.exists_between (show b₀.1 < a from b₀.2)
  refine ⟨b, hb, ?_⟩
  have := val_mono (x.anti h₁.le)
  rw [valDist_of_le (x.anti h₂.le)]
  linarith

theorem isClosed_steps_mem {S : Set L} (hS : valClosure S ⊆ S) : IsClosed {x : LatticeFiltration L | ∀ a, x.step a ∈ S} := by
  refine IsSeqClosed.isClosed fun x y hx lim a => ?_
  obtain ⟨k, -, conv⟩ := exists_subseq_step_dist_tendsto_zero lim
  have mem : ∀ᵐ b, y.step b ∈ S := by
    filter_upwards [conv] with b hb
    refine hS fun ε hε => ?_
    obtain ⟨n, hn⟩ := (hb.eventually (gt_mem_nhds hε)).exists
    exact ⟨_, hx (k n) b, by rwa [valDist_comm]⟩
  refine hS fun ε hε => ?_
  obtain ⟨b, hb, hClose⟩ := approximate_step_of_dense y (Measure.dense_of_ae mem) a hε
  exact ⟨_, hb, hClose⟩

theorem isClosed_le_pairs : IsClosed {p : LatticeFiltration L × LatticeFiltration L | p.1 ≤ p.2} := by
  refine IsSeqClosed.isClosed fun p q hp lim => ?_
  obtain ⟨k, hk, convFirst⟩ := exists_subseq_step_dist_tendsto_zero lim.fst_nhds
  obtain ⟨m, hm, convSecond⟩ := exists_subseq_step_dist_tendsto_zero (lim.snd_nhds.comp hk.tendsto_atTop)
  have le : ∀ᵐ a, q.1.step a ≤ q.2.step a := by
    filter_upwards [convFirst, convSecond] with a h₁ h₂
    exact le_of_tendsto_of_le (h₁.comp hm.tendsto_atTop) h₂ (.of_forall fun n => hp (k (m n)) a)
  exact le_of_dense (Measure.dense_of_ae le) fun _ h => h

end LatticeFiltration.ConeConstruction
end LinearSystems
end

-- Project 11 · P.M06609
section
open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
namespace LinearSystems
namespace LatticeFiltration.ConeConstruction
variable {L : Type*} [CompleteValuedLattice L]

theorem linearGrowth_id : MonotoneLinearGrowth id := ⟨monotone_id, 1, fun a => by simp⟩

theorem linearGrowth_clamp (A : ℝ≥0) : MonotoneLinearGrowth fun a => max (-A) (min A a) := by
  refine ⟨monotone_const.max (monotone_const.min monotone_id), A, fun a => ?_⟩
  have hA : (0 : ℝ) ≤ A := A.2
  have bound : |max (-(A : ℝ)) (min A a)| ≤ A :=
    abs_le.2 ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
  nlinarith [abs_nonneg a]

theorem lipschitz_clamp (A : ℝ≥0) : LipschitzWith 1 fun a : ℝ => max (-(A : ℝ)) (min A a) :=
  (LipschitzWith.id.const_min _).const_max _

theorem sub_clamp_sq (A : ℝ≥0) (a : ℝ) : (a - max (-(A : ℝ)) (min A a)) ^ 2 = max (|a| - A) 0 ^ 2 := by
  have hA : (0 : ℝ) ≤ A := A.2
  rcases le_total a (-A) with h₁ | h₁
  · rw [min_eq_right (by linarith), max_eq_left h₁, abs_of_nonpos (by linarith), max_eq_left (by linarith)]
    ring
  rcases le_total a A with h₂ | h₂
  · rw [min_eq_right h₂, max_eq_right h₁, max_eq_right (sub_nonpos.2 (abs_le.2 ⟨h₁, h₂⟩)), sub_self]
  · rw [min_eq_left h₂, max_eq_right (by linarith), abs_of_nonneg (by linarith), max_eq_left (by linarith)]

theorem round_down_error {δ : ℝ} (hδ : 0 < δ) (θ a : ℝ) : a - (θ + δ * ⌊(a - θ) / δ⌋) ∈ Icc 0 δ := by
  have h₁ := (le_div_iff₀' hδ).1 (Int.floor_le ((a - θ) / δ))
  have h₂ := (div_lt_iff₀' hδ).1 (Int.lt_floor_add_one ((a - θ) / δ))
  constructor <;> linarith

theorem linearGrowth_round_down {δ : ℝ} (hδ : 0 < δ) (θ : ℝ) : MonotoneLinearGrowth fun a => θ + δ * ⌊(a - θ) / δ⌋ := by
  refine ⟨fun a b h => ?_, 1 + δ, fun a => ?_⟩
  · have : ⌊(a - θ) / δ⌋ ≤ ⌊(b - θ) / δ⌋ := Int.floor_mono (by gcongr)
    gcongr
  · obtain ⟨h₁, h₂⟩ := round_down_error hδ θ a
    have h₃ := mul_nonneg hδ.le (abs_nonneg a)
    exact abs_le.2 ⟨by linarith [neg_abs_le a], by linarith [le_abs_self a]⟩

theorem dist_comp_comp_sq (φ ψ : ℝ → ℝ) (hφ : MonotoneLinearGrowth φ) (hψ : MonotoneLinearGrowth ψ) (x : LatticeFiltration L) :
    dist (comp φ hφ x) (comp ψ hψ x) ^ 2 = ∫ a, (φ a - ψ a) ^ 2 ∂x.distribution := by
  have m₁ := hφ.mono.measurable
  have m₂ := hψ.mono.measurable
  rw [dist_sq_eq_joint_integral, jointMeasure_comp, jointMeasure_self, Measure.map_map (by fun_prop) (by fun_prop),
    integral_map (by fun_prop) (by fun_prop)]
  rfl

theorem dist_comp_sq {φ : ℝ → ℝ} (h : MonotoneLinearGrowth φ) (x : LatticeFiltration L) :
    dist x (comp φ h x) ^ 2 = ∫ a, (a - φ a) ^ 2 ∂x.distribution := by
  simpa only [comp_id, id_eq] using dist_comp_comp_sq id φ linearGrowth_id h x

theorem lipschitz_comp {φ : ℝ → ℝ} (h : MonotoneLinearGrowth φ) {K : ℝ≥0} (hK : LipschitzWith K φ) :
    LipschitzWith K (comp φ h : LatticeFiltration L → LatticeFiltration L) := by
  have m := h.mono.measurable
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  refine (sq_le_sq₀ dist_nonneg (by positivity)).1 ?_
  rw [mul_pow, dist_sq_eq_joint_integral, dist_sq_eq_joint_integral, jointMeasure_comp, integral_map (by fun_prop) (by fun_prop), ← integral_const_mul]
  refine integral_mono_of_nonneg (.of_forall fun p => sq_nonneg _)
    (((memLp_fst_jointMeasure x y).sub (memLp_snd_jointMeasure x y)).integrable_sq.const_mul _) (.of_forall fun p => ?_)
  have := pow_le_pow_left₀ dist_nonneg (hK.dist_le_mul p.1 p.2) 2
  rwa [mul_pow, Real.dist_eq, Real.dist_eq, sq_abs, sq_abs] at this

theorem lipschitz_truncate (A : ℝ≥0) : LipschitzWith 1 (truncate A : LatticeFiltration L → LatticeFiltration L) := by
  rw [show (truncate A : LatticeFiltration L → LatticeFiltration L) = comp _ (linearGrowth_clamp A) from funext (truncate_eq_comp A _)]
  exact lipschitz_comp _ (lipschitz_clamp A)

theorem dist_truncate_sq (A : ℝ≥0) (x : LatticeFiltration L) : dist x (x.truncate A) ^ 2 = ∫ a, (max (|a| - A) 0) ^ 2 ∂x.distribution := by
  rw [truncate_eq_comp A (linearGrowth_clamp A), dist_comp_sq]
  simp only [sub_clamp_sq]

theorem le_of_integral_sq_bound {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ] {f : α → ℝ}
    {d δ : ℝ} (hδ : 0 ≤ δ) (hd : d ^ 2 = ∫ p, f p ^ 2 ∂μ) (hf : ∀ᵐ p ∂μ, |f p| ≤ δ) : d ≤ δ * √(μ.real univ) := by
  refine le_of_sq_le_sq (h := ?_) (by positivity)
  rw [hd, mul_pow, Real.sq_sqrt measureReal_nonneg, mul_comm, ← smul_eq_mul, ← integral_const]
  refine integral_mono_of_nonneg (.of_forall fun p => sq_nonneg _) (integrable_const _) ?_
  filter_upwards [hf] with p hp using sq_le_sq' (abs_le.1 hp).1 (abs_le.1 hp).2

theorem dist_discretize_le {δ θ : ℝ} (hδ : 0 < δ) (x : LatticeFiltration L) : dist x (x.discretize δ θ hδ) ≤ δ * √(totalValue L) := by
  rw [discretize_eq_comp hδ (linearGrowth_round_down hδ θ), ← distribution_univ x]
  refine le_of_integral_sq_bound hδ.le (dist_comp_sq _ x) (.of_forall fun a => ?_)
  obtain ⟨h₁, h₂⟩ := round_down_error hδ θ a
  rwa [abs_of_nonneg h₁]

theorem dist_le_of_le_shift {x y : LatticeFiltration L} {δ : ℝ} (hδ : 0 ≤ δ) (h₁ : x ≤ y.translate δ) (h₂ : y ≤ x.translate δ) :
    dist x y ≤ δ * √(totalValue L) := by
  have up := ae_le_shift h₁
  have down := ae_le_shift h₂
  rw [jointMeasure_swap x y] at down
  rw [← jointMeasure_univ x y]
  refine le_of_integral_sq_bound hδ (dist_sq_eq_joint_integral x y) ?_
  filter_upwards [up, ae_of_ae_map measurable_swap.aemeasurable down] with p hp hq
  rw [Prod.fst_swap, Prod.snd_swap] at hq
  exact abs_le.2 ⟨by linarith, by linarith⟩

theorem tendsto_truncate (x : LatticeFiltration L) : Tendsto (fun A : ℝ≥0 => truncate A x) atTop (𝓝 x) := by
  have lim : Tendsto (fun A : ℝ≥0 => ∫ a, (max (|a| - A) 0) ^ 2 ∂x.distribution) atTop (𝓝 (∫ _, (0 : ℝ) ∂x.distribution)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun a => a ^ 2) (.of_forall fun A => by fun_prop)
      (.of_forall fun A => .of_forall fun a => ?_) (memLp_two_id x).integrable_sq (.of_forall fun a => ?_)
    · rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs a]
      exact pow_le_pow_left₀ (le_max_right _ _) (max_le (sub_le_self _ A.2) (abs_nonneg a)) 2
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop ‖a‖₊] with A hA
      rw [max_eq_right (sub_nonpos.2 (show |a| ≤ A from hA)), zero_pow two_ne_zero]
  simp only [← dist_truncate_sq, integral_zero] at lim
  rw [tendsto_iff_dist_tendsto_zero]
  simpa only [Real.sqrt_sq dist_nonneg, Real.sqrt_zero, dist_comm] using lim.sqrt

end LatticeFiltration.ConeConstruction
end LinearSystems
end

-- Project 11 · P.M99878
section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
namespace LinearSystems
universe u

namespace LatticeFiltration
variable {L : Type*} [CompleteValuedLattice L]

open MetricCone
-- Half the sum realizes both midpoint bounds, so uniqueness identifies it.
theorem box_eq_sumFiltration (x y : LatticeFiltration L) : x ⊞₂ y = sumFiltration x y := by
  have left : dist x (scale (1 / 2) (sumFiltration x y)) ≤ 1 / 2 * dist x y := (ConeConstruction.dist_half_sum x y).le
  have right : dist (scale (1 / 2) (sumFiltration x y)) y ≤ (1 - 1 / 2) * dist x y := by
    rw [dist_comm, sumFiltration_comm, ConeConstruction.dist_half_sum, dist_comm]; linarith
  rw [box, HadamardSpace.mid, ← HadamardSpace.eq_geodesic_of_dist_le (by norm_num) left right, ← smul_eq_scale, ← mul_smul]
  norm_num

theorem step_box (x y : LatticeFiltration L) (c : ℝ) : (x ⊞₂ y).step c =
    ⨅ c' ∈ Set.Iio c, ⨆ a, x.step a ⊓ y.step (c' - a) := by rw [box_eq_sumFiltration, step_sum]

theorem coneInner_eq_integral (x y : LatticeFiltration L) : coneInner x y = ∫ p, p.1 * p.2 ∂jointMeasure x y := by
  rw [coneInner, coneNorm, coneNorm, zero_eq_const, ConeConstruction.dist_const_zero_sq, ConeConstruction.dist_const_zero_sq, ConeConstruction.dist_sq_eq_mixedMoments, ← mixedMoment]
  ring

theorem distribution_box (x y : LatticeFiltration L) : (x ⊞₂ y).distribution = (jointMeasure x y).map fun p => p.1 + p.2 := by
  rw [box_eq_sumFiltration, distribution_sum]

theorem integratedDegree_box_ge (deg : L → ℝ) (h0 : deg ⊥ = 0) (sup : ∀ a b, deg a + deg b ≤ deg (a ⊔ b) + deg (a ⊓ b))
    {x y : LatticeFiltration L} (hx : (Set.range x.step).Finite) (hy : (Set.range y.step).Finite) :
    integratedDegree deg x + integratedDegree deg y ≤ integratedDegree deg (x ⊞₂ y) := by
  rw [box_eq_sumFiltration]
  exact integratedDegree_add_le_sum deg ⊤ h0 (fun a _ b _ => sup a b) hx hy (fun _ => trivial) fun _ => trivial

theorem lipschitz_truncate (A : ℝ≥0) : LipschitzWith 1 (truncate A : LatticeFiltration L → LatticeFiltration L) := ConeConstruction.lipschitz_truncate A

theorem dist_truncate_sq (A : ℝ≥0) (x : LatticeFiltration L) : dist x (x.truncate A) ^ 2 = ∫ a, (max (|a| - A) 0) ^ 2 ∂x.distribution :=
  ConeConstruction.dist_truncate_sq A x

theorem dist_discretize_le {δ θ : ℝ} (hδ : 0 < δ) (x : LatticeFiltration L) : dist x (x.discretize δ θ hδ) ≤ δ * √(totalValue L) :=
  ConeConstruction.dist_discretize_le hδ x

theorem integratedDegree_box_ge_and_mem (deg : L → ℝ) (P : Sublattice L) (h0 : deg ⊥ = 0)
    (sup : ∀ a ∈ P, ∀ b ∈ P, deg a + deg b ≤ deg (a ⊔ b) + deg (a ⊓ b)) {x y : LatticeFiltration L}
    (hx : (Set.range x.step).Finite) (hy : (Set.range y.step).Finite) (hx' : ∀ a, x.step a ∈ P)
    (hy' : ∀ a, y.step a ∈ P) :
    integratedDegree deg x + integratedDegree deg y ≤ integratedDegree deg (x ⊞₂ y) ∧ ∀ a, (x ⊞₂ y).step a ∈ P := by
  rw [box_eq_sumFiltration]
  exact ⟨integratedDegree_add_le_sum deg P h0 sup hx hy hx' hy', sum_step_mem_sublattice hx hx' hy'⟩

theorem box_mono {x x' y y' : LatticeFiltration L} (h : x ≤ x') (h' : y ≤ y') : x ⊞₂ y ≤ x' ⊞₂ y' := by
  rw [box_eq_sumFiltration, box_eq_sumFiltration]; exact ConeConstruction.sum_mono h h'

theorem jointMeasure_box_right (x y : LatticeFiltration L) : jointMeasure x (x ⊞₂ y) = (jointMeasure x y).map fun p => (p.1, p.1 + p.2) := by
  rw [box_eq_sumFiltration, jointMeasure_sum_right]

theorem box_const (x : LatticeFiltration L) (c : ℝ) : x ⊞₂ const c = x.translate c := by rw [box_eq_sumFiltration, ConeConstruction.sum_const]

theorem box_shift (x y : LatticeFiltration L) (c : ℝ) : x.translate c ⊞₂ y = (x ⊞₂ y).translate c := by
  rw [box_eq_sumFiltration, box_eq_sumFiltration, ConeConstruction.sum_shift]

theorem box_comp_comp (φ ψ : ℝ → ℝ) (hφ : MonotoneLinearGrowth φ) (hψ : MonotoneLinearGrowth ψ) (h : MonotoneLinearGrowth (φ + ψ)) (x : LatticeFiltration L) :
    comp φ hφ x ⊞₂ comp ψ hψ x = comp (φ + ψ) h x := by rw [box_eq_sumFiltration, ConeConstruction.sum_comp_comp]

theorem box_comp_box_comp (φ ψ : ℝ → ℝ) (hφ : MonotoneLinearGrowth φ) (hψ : MonotoneLinearGrowth ψ) (h : MonotoneLinearGrowth (φ + ψ)) (V x : LatticeFiltration L) :
    comp φ hφ V ⊞₂ (comp ψ hψ V ⊞₂ x) = comp (φ + ψ) h V ⊞₂ x := by
  rw [box_eq_sumFiltration, box_eq_sumFiltration, box_eq_sumFiltration, ConeConstruction.sum_comp_sum_comp]

theorem comp_id (h : MonotoneLinearGrowth id) (x : LatticeFiltration L) : comp id h x = x := ConeConstruction.comp_id h x

theorem smul_eq_comp (t : ℝ≥0) (h : MonotoneLinearGrowth fun a => t * a) (x : LatticeFiltration L) : t • x = comp _ h x := ConeConstruction.scale_eq_comp t h x

theorem truncate_eq_comp (A : ℝ≥0) (h : MonotoneLinearGrowth fun a => max (-A) (min A a)) (x : LatticeFiltration L) : truncate A x = comp _ h x :=
  ConeConstruction.truncate_eq_comp A h x

theorem dist_comp_comp_sq (φ ψ : ℝ → ℝ) (hφ : MonotoneLinearGrowth φ) (hψ : MonotoneLinearGrowth ψ) (x : LatticeFiltration L) :
    dist (comp φ hφ x) (comp ψ hψ x) ^ 2 = ∫ a, (φ a - ψ a) ^ 2 ∂x.distribution := ConeConstruction.dist_comp_comp_sq φ ψ hφ hψ x

theorem lipschitz_comp {φ : ℝ → ℝ} (h : MonotoneLinearGrowth φ) {K : ℝ≥0} (hK : LipschitzWith K φ) :
    LipschitzWith K (comp φ h : LatticeFiltration L → LatticeFiltration L) := ConeConstruction.lipschitz_comp h hK

theorem tendsto_truncate (x : LatticeFiltration L) : Tendsto (fun A : ℝ≥0 => truncate A x) atTop (𝓝 x) := ConeConstruction.tendsto_truncate x

theorem dist_le_of_le_shift {x y : LatticeFiltration L} {δ : ℝ} (hδ : 0 ≤ δ) (h₁ : x ≤ y.translate δ) (h₂ : y ≤ x.translate δ) :
    dist x y ≤ δ * √(totalValue L) := ConeConstruction.dist_le_of_le_shift hδ h₁ h₂

theorem isClosed_le_pairs : IsClosed {p : LatticeFiltration L × LatticeFiltration L | p.1 ≤ p.2} := ConeConstruction.isClosed_le_pairs

theorem isClosed_steps_mem {S : Set L} (hS : ValuedLattice.valClosure S ⊆ S) : IsClosed {x : LatticeFiltration L | ∀ a, x.step a ∈ S} :=
  ConeConstruction.isClosed_steps_mem hS

end LatticeFiltration

end LinearSystems
end

end RationalAbcReading.LocalGeometry
end
