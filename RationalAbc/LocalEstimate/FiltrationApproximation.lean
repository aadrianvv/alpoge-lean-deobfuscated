import RationalAbc.LocalEstimate.FiltrationIdentities

/-!
# Finite-step approximation and distribution identities

P.M26432 imposes a cutoff R. A step is top at every level ≤ −R and
bottom at every level > R. If two filtrations have this bound, R ≥ 0
and each directed relative value of matching steps is at most ε,
their distance is at most √(16 R² ε). Discretization and truncation
give a finite approximation. Replacing each step by a suitable finite
join gives another approximation with all steps in a prescribed dense,
join-closed family containing both endpoints.

P.M65838 computes the integral of the positive part of the coordinate
difference by measuring the region between the two levels. If the first
moments agree, twice this integral gives the absolute difference integral.
P.M20347 derives the distribution of a candidate sum from step bounds
and a first moment inequality.

P.M95519 repeats a signed-step argument from P.M03773 in the public
filtration namespace. Equality in superadditivity passes to the indicator
of every step by left continuity. P.M77897 supplies an associativity
criterion with an explicit distributivity assumption on finite joins
of the relevant step intersections.
-/

noncomputable section
namespace RationalAbcReading.LocalGeometry
open RationalAbcReading.Lifts

-- Project 11 · P.M26432
section
open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
namespace LinearSystems

namespace ValuedLattice
variable {L : Type*} [Lattice L] [ValuedLattice L]

theorem rel_le_latticeDistance (a b : L) : rel a b ≤ latticeDistance a b := sub_le_sub_right (val_le_of_le le_sup_left) _

theorem rel_finset_sup_le [OrderBot L] {J : Type*} (s : Finset J) (a : J → L) (c : L) :
    rel (s.sup a) c ≤ ∑ j ∈ s, rel (a j) c := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [relative_zero]
  | insert j s hj ih =>
    rw [Finset.sup_insert, Finset.sum_insert hj]
    exact (rel_sup_left_le _ _ _).trans (add_le_add le_rfl ih)
end ValuedLattice

namespace LatticeFiltration
open MetricCone ValuedLattice
variable {L : Type*} [CompleteValuedLattice L]

structure BoundedLevels (x : LatticeFiltration L) (R : ℝ) : Prop where
  low : ∀ a ≤ -R, x.step a = ⊤
  high : ∀ a > R, x.step a = ⊥

theorem boundedLevels_truncate (x : LatticeFiltration L) (R : ℝ≥0) : BoundedLevels (x.truncate R) R where
  low a ha := by rw [step_truncate, ite_eq_left ha]
  high a ha := by
    rw [step_truncate, ite_eq_right ha.not_ge, ite_eq_right]
    exact fun h => by linarith [R.coe_nonneg]

theorem exists_same_step_left {x : LatticeFiltration L} (hx : (range x.step).Finite) (a : ℝ) : ∃ b < a, x.step b = x.step a := by
  obtain ⟨b, hb, hMinimalStep⟩ := Set.Finite.exists_minimalFor' x.step (Iio a) (hx.subset (image_subset_range _ _))
    ⟨a - 1, by simp⟩
  refine ⟨b, hb, le_antisymm ?_ (x.anti (le_of_lt hb))⟩
  rw [x.left a]
  refine le_iInf₂ fun c hc => ?_
  rcases le_total b c with h | h
  · exact hMinimalStep hc (x.anti h)
  · exact x.anti h

theorem integrable_of_level_bounds {s : ℝ → L} (anti : Antitone s) {R : ℝ} (low : ∀ a ≤ -R, s a = ⊤)
    (high : ∀ a > R, s a = ⊥) : IntegrableOn (fun a => a * val (s a)) (Ioi 0) ∧
      IntegrableOn (fun a => a * (totalValue L - val (s a))) (Iio 0) := by
  have hValueAnti : Antitone fun a => val (s a) := fun a b h => val_le_of_le (anti h)
  have hI : IntegrableOn (fun a => val (s a)) (Icc (-|R|) |R|) := (hValueAnti.antitoneOn _).integrableOn_isCompact isCompact_Icc
  have hR := le_abs_self R
  constructor
  · refine (hI.continuousOn_mul continuousOn_id isCompact_Icc).of_forall_sdiff_eq_zero measurableSet_Ioi fun a ha => ?_
    have : |R| < a := by
      by_contra h
      exact ha.2 ⟨by linarith [abs_nonneg R, mem_Ioi.1 ha.1], not_lt.1 h⟩
    rw [high a (hR.trans_lt this), CompleteValuedLattice.val_bot, mul_zero]
  · have hI' : IntegrableOn (fun a => totalValue L - val (s a)) (Icc (-|R|) |R|) :=
      (integrableOn_const measure_Icc_lt_top.ne).sub hI
    refine (hI'.continuousOn_mul continuousOn_id isCompact_Icc).of_forall_sdiff_eq_zero measurableSet_Iio fun a ha => ?_
    have : a < -|R| := by
      by_contra h
      exact ha.2 ⟨not_lt.1 h, by linarith [abs_nonneg R, mem_Iio.1 ha.1]⟩
    rw [low a (by linarith), totalValue, sub_self, mul_zero]

theorem isFiltration_of_monotone_finite {x : LatticeFiltration L} (hx : (range x.step).Finite) {R : ℝ} (hR : BoundedLevels x R) {f : L → L}
    (hf : Monotone f) (top : f ⊤ = ⊤) (bot : f ⊥ = ⊥) : IsFiltration fun a => f (x.step a) := by
  have anti : Antitone fun a => f (x.step a) := hf.comp_antitone x.anti
  have low : ∀ a ≤ -R, f (x.step a) = ⊤ := fun a ha => by rw [hR.low a ha, top]
  have high : ∀ a > R, f (x.step a) = ⊥ := fun a ha => by rw [hR.high a ha, bot]
  refine ⟨anti, fun a => le_antisymm (le_iInf₂ fun b hb => anti (le_of_lt hb)) ?_,
    top_le_iff.1 (le_iSup_of_le (-R) (low _ le_rfl).ge), le_bot_iff.1 (iInf_le_of_le (R + 1) (high _ (by simp)).le),
    (integrable_of_level_bounds anti low high).1, (integrable_of_level_bounds anti low high).2⟩
  obtain ⟨b, hb, e⟩ := exists_same_step_left hx a
  exact iInf₂_le_of_le b hb (congrArg f e).le

theorem shiftedRelativeIntegral_le_of_bounded {x y : LatticeFiltration L} {R ε : ℝ} (hx : BoundedLevels x R) (hy : BoundedLevels y R)
    (h : ∀ a, rel (x.step a) (y.step a) ≤ ε) {r : ℝ} (hr : 0 < r) :
    shiftedRelativeIntegral x y r ≤ (Ioc 0 (2 * R)).indicator (fun _ => 2 * R * ε) r := by
  have hε : 0 ≤ ε := (rel_nonneg _ _).trans (h 0)
  rcases le_or_gt r (2 * R) with hr' | hr'
  · rw [indicator_of_mem (mem_Ioc.2 ⟨hr, hr'⟩)]
    calc shiftedRelativeIntegral x y r ≤ ∫ a, (Ioc (-R) R).indicator (fun _ => ε) a := by
          refine integral_mono_of_nonneg (.of_forall fun a => rel_nonneg _ _)
            ((integrableOn_const measure_Ioc_lt_top.ne).integrable_indicator measurableSet_Ioc)
            (.of_forall fun a => ?_)
          by_cases ha : a ∈ Ioc (-R) R
          · rw [indicator_of_mem ha]
            exact (rel_anti_right _ (y.anti (by linarith))).trans (h a)
          · rw [indicator_of_notMem ha]
            refine (relative_zero ?_).le
            rcases le_or_gt a (-R) with h₁ | h₁
            · rw [hy.low (a - r) (by linarith)]; exact le_top
            · rw [hx.high a (not_le.1 fun h₂ => ha ⟨h₁, h₂⟩)]; exact bot_le
      _ = 2 * R * ε := by
          rw [integral_indicator_const _ measurableSet_Ioc, Real.volume_real_Ioc_of_le (by linarith), smul_eq_mul]
          ring
  · rw [indicator_of_notMem fun h' => h'.2.not_gt hr']
    refine (integral_eq_zero_of_ae (.of_forall fun a => relative_zero ?_)).le
    rcases le_or_gt a R with h₁ | h₁
    · rw [hy.low (a - r) (by linarith)]; exact le_top
    · rw [hx.high a h₁]; exact bot_le

theorem shiftedRelativeIntegral_nonneg (x y : LatticeFiltration L) (r : ℝ) : 0 ≤ shiftedRelativeIntegral x y r := integral_nonneg fun _ => rel_nonneg _ _

theorem dist_le_of_bounded_rel {x y : LatticeFiltration L} {R ε : ℝ} (hR : 0 ≤ R) (hx : BoundedLevels x R) (hy : BoundedLevels y R)
    (h : ∀ a, rel (x.step a) (y.step a) ≤ ε) (h' : ∀ a, rel (y.step a) (x.step a) ≤ ε) :
    dist x y ≤ √(16 * R ^ 2 * ε) := by
  have hi : Integrable ((Ioc 0 (2 * R)).indicator fun _ : ℝ => 2 * R * ε) :=
    (integrableOn_const measure_Ioc_lt_top.ne).integrable_indicator measurableSet_Ioc
  have hε : 0 ≤ ε := (rel_nonneg _ _).trans (h 0)
  rw [dist_eq_sqrt_integral]
  refine Real.sqrt_le_sqrt ?_
  calc 2 * ∫ r in Ioi (0:ℝ), (shiftedRelativeIntegral x y r + shiftedRelativeIntegral y x r)
      ≤ 2 * ∫ r in Ioi (0:ℝ), 2 * (Ioc 0 (2 * R)).indicator (fun _ => 2 * R * ε) r := by
        refine mul_le_mul_of_nonneg_left (integral_mono_of_nonneg
          (.of_forall fun r => add_nonneg (shiftedRelativeIntegral_nonneg _ _ _) (shiftedRelativeIntegral_nonneg _ _ _)) (hi.const_mul 2).integrableOn
          (ae_restrict_of_forall_mem measurableSet_Ioi fun r hr => ?_)) zero_le_two
        have h₁ := shiftedRelativeIntegral_le_of_bounded hx hy h hr
        have h₂ := shiftedRelativeIntegral_le_of_bounded hy hx h' hr
        dsimp only
        linarith
    _ = 16 * R ^ 2 * ε := by
        rw [integral_const_mul, integral_indicator_const _ measurableSet_Ioc,
          measureReal_restrict_apply measurableSet_Ioc, inter_eq_left.2 Ioc_subset_Ioi_self,
          Real.volume_real_Ioc_of_le (by linarith), smul_eq_mul]
        ring

theorem dist_truncate_nat_tendsto_zero (x : LatticeFiltration L) : Tendsto (fun n : ℕ => dist x (x.truncate n)) atTop (𝓝 0) := by
  have lim : Tendsto (fun n : ℕ => ∫ a, (max (|a| - n) 0) ^ 2 ∂x.distribution) atTop (𝓝 (∫ _, (0 : ℝ) ∂x.distribution)) := by
    refine tendsto_integral_of_dominated_convergence (fun a => a ^ 2) (fun n => by fun_prop)
      (memLp_two_id x).integrable_sq (fun n => .of_forall fun a => ?_) (.of_forall fun a => ?_)
    · rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs a]
      exact pow_le_pow_left₀ (le_max_right _ _) (max_le (sub_le_self _ n.cast_nonneg) (abs_nonneg a)) 2
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop |a|] with n hn
      rw [max_eq_right (sub_nonpos.2 hn), sq, mul_zero]
  rw [integral_zero] at lim
  have := lim.sqrt
  rw [Real.sqrt_zero] at this
  refine this.congr fun n => ?_
  rw [← NNReal.coe_natCast n, ← dist_truncate_sq, Real.sqrt_sq dist_nonneg]

theorem finite_steps_truncate_discretize (x : LatticeFiltration L) {δ : ℝ} (θ : ℝ) (hδ : 0 < δ) (R : ℝ≥0) :
    (range ((x.discretize δ θ hδ).truncate R).step).Finite := by
  refine (((finite_Icc ⌈(-R - θ) / δ⌉ ⌈(R - θ) / δ⌉).image fun k : ℤ => x.step (θ + δ * k)).insert ⊥
    |>.insert ⊤).subset ?_
  rintro _ ⟨a, rfl⟩
  rw [step_truncate]
  split_ifs with h₁ h₂
  · simp
  · refine .inr (.inr ⟨⌈(a - θ) / δ⌉, ⟨Int.ceil_mono ?_, Int.ceil_mono ?_⟩, rfl⟩) <;> gcongr
    exact (not_le.1 h₁).le
  · simp

theorem exists_finite_approximation (x : LatticeFiltration L) {ε : ℝ} (hε : 0 < ε) :
    ∃ (y : LatticeFiltration L) (R : ℝ≥0), (range y.step).Finite ∧ BoundedLevels y R ∧ dist x y < ε := by
  obtain ⟨n, hn⟩ := ((dist_truncate_nat_tendsto_zero x).eventually_lt_const (half_pos hε)).exists
  have hm : 0 < √(totalValue L) + 1 := by positivity
  have hδ : 0 < ε / 2 / (√(totalValue L) + 1) := by positivity
  refine ⟨(x.discretize _ 0 hδ).truncate n, n, finite_steps_truncate_discretize x 0 hδ n, boundedLevels_truncate _ _, ?_⟩
  have h₁ := dist_triangle x (x.truncate n) ((x.discretize _ 0 hδ).truncate n)
  have h₂ := (lipschitz_truncate (L := L) n).dist_le_mul x (x.discretize _ 0 hδ)
  have h₃ := dist_discretize_le (θ := 0) hδ x
  have h₄ : ε / 2 / (√(totalValue L) + 1) * √(totalValue L) ≤ ε / 2 := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hm]
    exact mul_le_mul_of_nonneg_left (by linarith) (half_pos hε).le
  rw [NNReal.coe_one, one_mul] at h₂
  linarith

theorem monotone_approximation_on_finset {𝒟 : Set L} (top : ⊤ ∈ 𝒟) (bot : ⊥ ∈ 𝒟) (sup : ∀ a ∈ 𝒟, ∀ b ∈ 𝒟, a ⊔ b ∈ 𝒟)
    (dense : ∀ a, ∀ ε > 0, ∃ b ∈ 𝒟, latticeDistance a b < ε) (s : Finset L) (hs : ⊤ ∈ s) {ε : ℝ} (hε : 0 < ε) :
    ∃ f : L → L, Monotone f ∧ f ⊤ = ⊤ ∧ f ⊥ = ⊥ ∧ (∀ a, f a ∈ 𝒟) ∧
      ∀ a ∈ s, rel a (f a) ≤ ε ∧ rel (f a) a ≤ ε := by
  classical
  have hcard : (1 : ℝ) ≤ s.card := Nat.one_le_cast.2 (Finset.card_pos.2 ⟨_, hs⟩)
  have hε' : 0 < ε / s.card := by positivity
  have hClose : ∀ a, ∃ b ∈ 𝒟, latticeDistance a b ≤ ε / s.card ∧ (a = ⊤ → b = ⊤) ∧ (a = ⊥ → b = ⊥) := fun a => by
    by_cases h : a = ⊤ ∨ a = ⊥
    · exact ⟨a, by rcases h with rfl | rfl <;> assumption, by rw [valDist_self]; exact hε'.le, id, id⟩
    · obtain ⟨b, hb, hab⟩ := dense a _ hε'
      exact ⟨b, hb, hab.le, fun e => absurd (.inl e) h, fun e => absurd (.inr e) h⟩
  choose w hw hApprox hTop hBot using hClose
  refine ⟨fun a => (s.filter (· ≤ a)).sup w, fun a b h => Finset.sup_mono fun c hc => ?_, ?_, ?_, fun a => ?_,
    fun a ha => ⟨?_, ?_⟩⟩
  · exact Finset.mem_filter.2 ⟨(Finset.mem_filter.1 hc).1, (Finset.mem_filter.1 hc).2.trans h⟩
  · exact top_le_iff.1 ((hTop ⊤ rfl).ge.trans (Finset.le_sup (Finset.mem_filter.2 ⟨hs, le_rfl⟩)))
  · exact le_bot_iff.1 (Finset.sup_le fun c hc => (hBot c (le_bot_iff.1 (Finset.mem_filter.1 hc).2)).le)
  · exact Finset.sup_induction bot (fun a ha b hb => sup a ha b hb) fun c _ => hw c
  · calc rel a ((s.filter (· ≤ a)).sup w) ≤ rel a (w a) :=
          rel_anti_right a (Finset.le_sup (f := w) (Finset.mem_filter.2 ⟨ha, le_rfl⟩))
      _ ≤ ε / s.card := (rel_le_latticeDistance _ _).trans (hApprox a)
      _ ≤ ε := div_le_self hε.le hcard
  · calc rel ((s.filter (· ≤ a)).sup w) a ≤ ∑ c ∈ s.filter (· ≤ a), rel (w c) a := rel_finset_sup_le _ _ _
      _ ≤ ∑ c ∈ s.filter (· ≤ a), ε / s.card := Finset.sum_le_sum fun c hc =>
          (rel_anti_right _ (Finset.mem_filter.1 hc).2).trans ((rel_le_latticeDistance _ _).trans (valDist_comm c _ ▸ hApprox c))
      _ ≤ ∑ _c ∈ s, ε / s.card :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => hε'.le
      _ = ε := by rw [Finset.sum_const, nsmul_eq_mul, mul_div_cancel₀ _ (by positivity)]

-- Spend half of ε on a finite approximation and the rest on moving its finitely many steps.
theorem dense_finite_steps_of_dense {𝒟 : Set L} (top : ⊤ ∈ 𝒟) (bot : ⊥ ∈ 𝒟) (sup : ∀ a ∈ 𝒟, ∀ b ∈ 𝒟, a ⊔ b ∈ 𝒟)
    (dense : ∀ a, ∀ ε > 0, ∃ b ∈ 𝒟, latticeDistance a b < ε) :
    Dense {y : LatticeFiltration L | (range y.step).Finite ∧ ∀ a, y.step a ∈ 𝒟} := by
  refine Metric.dense_iff.2 fun x ε hε => ?_
  obtain ⟨y, R, hy, hR, hxy⟩ := exists_finite_approximation x (half_pos hε)
  have hpos : 0 < 16 * (R : ℝ) ^ 2 + 1 := by positivity
  have hη : 0 < (ε / 2) ^ 2 / (16 * (R : ℝ) ^ 2 + 1) := by positivity
  obtain ⟨f, mono, ftop, fbot, hf, hClose⟩ := monotone_approximation_on_finset top bot sup dense hy.toFinset
    (hy.mem_toFinset.2 ⟨-R, hR.low _ le_rfl⟩) hη
  let z : LatticeFiltration L := ofLaws _ (isFiltration_of_monotone_finite hy hR mono ftop fbot)
  have hz : BoundedLevels z R := ⟨fun a ha => (congrArg f (hR.low a ha)).trans ftop,
    fun a ha => (congrArg f (hR.high a ha)).trans fbot⟩
  have hyz : dist y z ≤ ε / 2 := by
    refine (dist_le_of_bounded_rel R.coe_nonneg hR hz (fun a => (hClose _ (hy.mem_toFinset.2 ⟨a, rfl⟩)).1)
      fun a => (hClose _ (hy.mem_toFinset.2 ⟨a, rfl⟩)).2).trans (Real.sqrt_le_iff.2 ⟨(half_pos hε).le, ?_⟩)
    rw [← mul_div_assoc, div_le_iff₀ hpos]
    nlinarith [sq_nonneg (ε / 2)]
  refine ⟨z, ?_, (hy.image f).subset (by rintro _ ⟨a, rfl⟩; exact ⟨_, ⟨a, rfl⟩, rfl⟩), fun a => hf _⟩
  rw [Metric.mem_ball, dist_comm]
  linarith [dist_triangle x y z]

theorem step_box_mem_inf_sup_meets (x y : LatticeFiltration L) (c : ℝ) :
    (x ⊞₂ y).step c ∈ sInf '' 𝒫 (sSup '' 𝒫 image2 (· ⊓ ·) (range x.step) (range y.step)) := by
  refine ⟨(fun c' => ⨆ a, x.step a ⊓ y.step (c' - a)) '' Iio c, ?_, by rw [step_box, sInf_image]⟩
  rintro _ ⟨c', -, rfl⟩
  refine ⟨range fun a => x.step a ⊓ y.step (c' - a), ?_, rfl⟩
  rintro _ ⟨a, rfl⟩
  exact mem_image2_of_mem (mem_range_self _) (mem_range_self _)

theorem finite_steps_box {x y : LatticeFiltration L} (hx : (range x.step).Finite) (hy : (range y.step).Finite) :
    (range (x ⊞₂ y).step).Finite :=
  ((((hx.image2 _ hy).powerset.image _).powerset).image _).subset (range_subset_iff.2 (step_box_mem_inf_sup_meets x y))

theorem step_box_mem_of_finite {𝒟 : Set L} (sup : ∀ s : Set L, s.Finite → s ⊆ 𝒟 → sSup s ∈ 𝒟)
    (inf : ∀ s : Set L, s.Finite → s ⊆ 𝒟 → sInf s ∈ 𝒟) {x y : LatticeFiltration L} (hx : (range x.step).Finite)
    (hy : (range y.step).Finite) (hx' : ∀ a, x.step a ∈ 𝒟) (hy' : ∀ a, y.step a ∈ 𝒟) (c : ℝ) :
    (x ⊞₂ y).step c ∈ 𝒟 := by
  have fin := hx.image2 (· ⊓ ·) hy
  have hMeets : image2 (· ⊓ ·) (range x.step) (range y.step) ⊆ 𝒟 := by
    rintro _ ⟨_, ⟨a, rfl⟩, _, ⟨b, rfl⟩, rfl⟩
    have := inf {x.step a, y.step b} (toFinite _) (insert_subset (hx' a) (singleton_subset_iff.2 (hy' b)))
    rwa [sInf_pair] at this
  obtain ⟨s, hs, e⟩ := step_box_mem_inf_sup_meets x y c
  rw [← e]
  refine inf s ((fin.powerset.image _).subset hs) fun b hb => ?_
  obtain ⟨t, ht, rfl⟩ := hs hb
  exact sup t (fin.subset ht) (Subset.trans ht hMeets)

end LatticeFiltration

end LinearSystems
end

-- Project 11 · P.M65838
section
open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
namespace LinearSystems

theorem integral_grid_steps {f : ℝ → ℝ} {δ : ℝ} (hδ : 0 < δ) {r : ℕ} (hf : ∀ a, f a = f (δ * ⌈a / δ⌉))
    (low : ∀ a ≤ -(r * δ), f a = 0) (high : ∀ a > r * δ, f a = 0) :
    ∫ a, f a = δ * ∑ i ∈ Finset.Ioc (-(r : ℤ)) r, f (i * δ) := by
  have mem : ∀ (i : ℤ) a, a ∈ Ioc ((i - 1) * δ) (i * δ) ↔ ⌈a / δ⌉ = i := fun i a => by
    rw [Int.ceil_eq_iff, lt_div_iff₀ hδ, div_le_iff₀ hδ, mem_Ioc]
  have split : f = fun a => ∑ i ∈ Finset.Ioc (-(r : ℤ)) r,
      (Ioc ((i - 1) * δ) (i * δ)).indicator (fun _ => f (i * δ)) a := by
    funext a
    simp only [indicator_apply, mem, Finset.sum_ite_eq, Finset.mem_Ioc]
    split_ifs with h
    · rw [hf a, mul_comm]
    · rcases not_and_or.1 h with h | h
      · refine low a ?_
        have := Int.ceil_le.1 (not_lt.1 h)
        rw [div_le_iff₀ hδ] at this
        simpa using this
      · refine high a ?_
        have := Int.lt_ceil.1 (not_le.1 h)
        rw [lt_div_iff₀ hδ] at this
        simpa using this
  rw [split, integral_finsetSum _ fun i _ =>
    (integrableOn_const measure_Ioc_lt_top.ne).integrable_indicator measurableSet_Ioc, ← split, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_indicator_const _ measurableSet_Ioc, Real.volume_real_Ioc_of_le (by linarith), smul_eq_mul]
  ring

namespace LatticeFiltration
open MetricCone ValuedLattice
variable {L : Type*} [CompleteValuedLattice L]

theorem boundedLevels_of_finite {x : LatticeFiltration L} (hx : (range x.step).Finite) : ∃ R : ℝ≥0, BoundedLevels x R := by
  have hx' : (x.step '' univ).Finite := by rwa [image_univ]
  obtain ⟨b, -, hMinimalStep⟩ := Set.Finite.exists_minimalFor' x.step univ hx' univ_nonempty
  obtain ⟨c, -, hmax⟩ := Set.Finite.exists_maximalFor' x.step univ hx' univ_nonempty
  have hb : x.step b = ⊥ := by
    refine le_bot_iff.1 (x.bot ▸ le_iInf fun a => ?_)
    rcases le_total b a with h | h
    exacts [hMinimalStep trivial (x.anti h), x.anti h]
  have hc : x.step c = ⊤ := by
    refine top_le_iff.1 (x.top ▸ iSup_le fun a => ?_)
    rcases le_total c a with h | h
    exacts [x.anti h, hmax trivial (x.anti h)]
  refine ⟨⟨|b| + |c|, by positivity⟩, fun a ha => top_le_iff.1 (hc ▸ x.anti ?_),
    fun a ha => le_bot_iff.1 (hb ▸ x.anti ?_)⟩
  · change a ≤ -(|b| + |c|) at ha
    linarith [neg_abs_le c, abs_nonneg b]
  · change |b| + |c| < a at ha
    linarith [le_abs_self b, abs_nonneg c]

theorem integrable_comp_step_of_finite {x : LatticeFiltration L} (hx : (range x.step).Finite) (χ : L → ℝ) (h₀ : χ ⊥ = 0) (h₁ : χ ⊤ = 0) :
    Integrable fun a => χ (x.step a) := by
  classical
  obtain ⟨R, hR⟩ := boundedLevels_of_finite hx
  have split : (fun a => χ (x.step a)) = fun a => ∑ S ∈ hx.toFinset,
      (x.step ⁻¹' {S} ∩ Icc (-(R : ℝ)) R).indicator (fun _ => χ S) a := by
    funext a
    rw [Finset.sum_eq_single (x.step a) (fun S _ hS => indicator_of_notMem (fun h => hS h.1.symm) _) (by simp)]
    by_cases ha : a ∈ Icc (-(R : ℝ)) R
    · rw [indicator_of_mem (by exact ⟨rfl, ha⟩)]
    · rw [indicator_of_notMem fun h => ha h.2]
      rcases not_and_or.1 ha with h | h
      · rw [hR.low a (not_le.1 h).le, h₁]
      · rw [hR.high a (not_le.1 h), h₀]
  rw [split]
  refine integrable_finsetSum _ fun S _ => IntegrableOn.integrable_indicator
    (integrableOn_const ((measure_mono inter_subset_right).trans_lt measure_Icc_lt_top).ne) ?_
  exact (ordConnected_singleton.preimage_anti x.anti).measurableSet.inter measurableSet_Icc

theorem firstMoment_box (x y : LatticeFiltration L) : (x ⊞₂ y).firstMoment = x.firstMoment + y.firstMoment := by
  rw [firstMoment, distribution_box, integral_map (by fun_prop) (by fun_prop),
    integral_add (integrable_fst x y) (integrable_snd x y), ← firstMoment_eq_integral_fst, ← firstMoment_eq_integral_snd]

theorem jointMeasure_Ici_prod_Iio (x y : LatticeFiltration L) (a : ℝ) :
    (jointMeasure x y).real (Ici a ×ˢ Iio a) = rel (x.step a) (y.step a) := by
  have h := measureReal_union (μ := jointMeasure x y) (s₁ := Ici a ×ˢ Iio a) (s₂ := Ici a ×ˢ Ici a)
    (disjoint_prod.2 (.inr (Iio_disjoint_Ici le_rfl))) (measurableSet_Ici.prod measurableSet_Ici)
  rw [← prod_union, Iio_union_Ici, jointMeasure_Ici_prod_univ, jointMeasure_Ici_prod_Ici] at h
  rw [rel, h, add_sub_cancel_right]

theorem integral_posPart_sub_eq_integral_rel (x y : LatticeFiltration L) :
    ∫ p, max (p.1 - p.2) 0 ∂jointMeasure x y = ∫ a, rel (x.step a) (y.step a) := by
  have hs : MeasurableSet {q : (ℝ × ℝ) × ℝ | q.1.2 < q.2 ∧ q.2 ≤ q.1.1} :=
    (measurableSet_lt measurable_fst.snd measurable_snd).inter (measurableSet_le measurable_snd measurable_fst.fst)
  have h₁ := Measure.prod_apply (μ := jointMeasure x y) (ν := volume) hs
  have h₂ := Measure.prod_apply_symm (μ := jointMeasure x y) (ν := volume) hs
  have e₁ : ∀ p : ℝ × ℝ, volume (Prod.mk p ⁻¹' {q : (ℝ × ℝ) × ℝ | q.1.2 < q.2 ∧ q.2 ≤ q.1.1}) =
      ENNReal.ofReal (max (p.1 - p.2) 0) := fun p => by
    rw [ENNReal.ofReal_max, ENNReal.ofReal_zero, max_eq_left zero_le, ← Real.volume_Ioc]
    rfl
  have e₂ : ∀ a : ℝ, jointMeasure x y ((fun p => (p, a)) ⁻¹' {q : (ℝ × ℝ) × ℝ | q.1.2 < q.2 ∧ q.2 ≤ q.1.1}) =
      ENNReal.ofReal (rel (x.step a) (y.step a)) := fun a => by
    rw [← jointMeasure_Ici_prod_Iio, ofReal_measureReal]
    congr 1
    ext p
    simp [and_comm]
  have m₁ : Antitone fun a => val (x.step a) := fun a b h => val_mono (x.anti h)
  have m₂ : Antitone fun a => val (x.step a ⊓ y.step a) := fun a b h => val_mono (inf_le_inf (x.anti h) (y.anti h))
  rw [integral_eq_lintegral_of_nonneg_ae (f := fun p : ℝ × ℝ => max (p.1 - p.2) 0)
      (.of_forall fun p => le_max_right _ _) (by fun_prop),
    integral_eq_lintegral_of_nonneg_ae (f := fun a => rel (x.step a) (y.step a)) (.of_forall fun a => rel_nonneg _ _)
      (m₁.measurable.sub m₂.measurable).aestronglyMeasurable]
  simp only [← e₁, ← e₂]
  rw [← h₁, ← h₂]

theorem integral_abs_sub_of_firstMoment_eq {x y : LatticeFiltration L} (h : x.firstMoment = y.firstMoment) :
    ∫ p, |p.1 - p.2| ∂jointMeasure x y = 2 * ∫ a, rel (x.step a) (y.step a) := by
  have int : Integrable (fun p : ℝ × ℝ => p.1 - p.2) (jointMeasure x y) := (integrable_fst x y).sub (integrable_snd x y)
  have e : ∀ p : ℝ × ℝ, |p.1 - p.2| = 2 * max (p.1 - p.2) 0 - (p.1 - p.2) := fun p => by
    rcases le_total 0 (p.1 - p.2) with h | h
    · rw [abs_of_nonneg h, max_eq_left h]; ring
    · rw [abs_of_nonpos h, max_eq_right h]; ring
  simp only [e]
  rw [integral_sub (int.pos_part.const_mul 2) int, integral_const_mul, integral_posPart_sub_eq_integral_rel,
    integral_sub (integrable_fst x y) (integrable_snd x y), ← firstMoment_eq_integral_fst, ← firstMoment_eq_integral_snd, h, sub_self, sub_zero]

theorem sq_bounds_of_boundedLevels {x y : LatticeFiltration L} {R : ℝ} (hx : BoundedLevels x R) (hy : BoundedLevels y R) :
    dist x y ^ 2 ≤ 2 * R * ∫ p, |p.1 - p.2| ∂jointMeasure x y ∧
      coneNorm y ^ 2 - coneNorm x ^ 2 ≤ 2 * R * ∫ p, |p.1 - p.2| ∂jointMeasure x y := by
  have r₁ : ∀ᵐ p ∂jointMeasure x y, p.1 ∈ Icc (-R) R := ae_of_ae_map measurable_fst.aemeasurable
    (by rw [map_fst_jointMeasure]; exact ae_mem_Icc_of_steps (hx.low _ le_rfl) hx.high)
  have r₂ : ∀ᵐ p ∂jointMeasure x y, p.2 ∈ Icc (-R) R := ae_of_ae_map measurable_snd.aemeasurable
    (by rw [map_snd_jointMeasure]; exact ae_mem_Icc_of_steps (hy.low _ le_rfl) hy.high)
  have int := (((integrable_fst x y).sub (integrable_snd x y)).abs).const_mul (2 * R)
  rw [← integral_const_mul]
  constructor
  · rw [dist_sq_eq_joint_integral]
    refine integral_mono_ae ((memLp_fst_jointMeasure x y).sub (memLp_snd_jointMeasure x y)).integrable_sq int ?_
    filter_upwards [r₁, r₂] with p h₁ h₂
    rw [← sq_abs, sq]
    exact mul_le_mul_of_nonneg_right (abs_le.2 ⟨by linarith [h₁.1, h₂.2], by linarith [h₁.2, h₂.1]⟩) (abs_nonneg _)
  · rw [coneNorm_sq_eq_integral, coneNorm_sq_eq_integral, ← map_snd_jointMeasure x y, ← map_fst_jointMeasure x y,
      integral_map measurable_snd.aemeasurable (by fun_prop), integral_map measurable_fst.aemeasurable (by fun_prop),
      ← integral_sub (memLp_snd_jointMeasure x y).integrable_sq (memLp_fst_jointMeasure x y).integrable_sq]
    refine integral_mono_ae ((memLp_snd_jointMeasure x y).integrable_sq.sub (memLp_fst_jointMeasure x y).integrable_sq) int ?_
    filter_upwards [r₁, r₂] with p h₁ h₂
    calc p.2 ^ 2 - p.1 ^ 2 = -(p.1 + p.2) * (p.1 - p.2) := by ring
      _ ≤ |-(p.1 + p.2)| * |p.1 - p.2| := by rw [← abs_mul]; exact le_abs_self _
      _ ≤ 2 * R * |p.1 - p.2| := mul_le_mul_of_nonneg_right
        (abs_le.2 ⟨by linarith [h₁.2, h₂.2], by linarith [h₁.1, h₂.1]⟩) (abs_nonneg _)

end LatticeFiltration
end LinearSystems
end

-- Project 11 · P.M20347
section
open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
namespace LinearSystems
namespace LatticeFiltration
open MetricCone
variable {L : Type*} [CompleteValuedLattice L]

theorem ae_fst_le_snd_of_steps {x y : LatticeFiltration L} (h : ∀ a, x.step a ≤ y.step a) : ∀ᵐ p ∂jointMeasure x y, p.1 ≤ p.2 := by
  have null : ∀ a : ℚ, ∀ᵐ p ∂jointMeasure x y, p ∉ Ici (a : ℝ) ×ˢ univ \ Ici (a : ℝ) ×ˢ Ici (a : ℝ) := fun a => by
    refine measure_eq_zero_iff_ae_notMem.1 ((measureReal_eq_zero_iff).1 ?_)
    rw [measureReal_sdiff (prod_mono le_rfl (subset_univ _)) (measurableSet_Ici.prod measurableSet_Ici),
      jointMeasure_Ici_prod_univ, jointMeasure_Ici_prod_Ici, inf_eq_left.2 (h _), sub_self]
  filter_upwards [ae_all_iff.2 null] with p hp
  by_contra hlt
  obtain ⟨a, h₂, h₁⟩ := exists_rat_btwn (not_le.1 hlt)
  exact hp a ⟨⟨h₁.le, mem_univ _⟩, fun hmem => h₂.not_ge hmem.2⟩

theorem distribution_eq_of_steps_and_moments {x y : LatticeFiltration L} (h : ∀ a, x.step a ≤ y.step a) (hm : y.firstMoment ≤ x.firstMoment) : x.distribution = y.distribution := by
  have eq : (fun p : ℝ × ℝ => p.1) =ᵐ[jointMeasure x y] fun p => p.2 := by
    rw [← integral_eq_iff_of_ae_le (integrable_fst x y) (integrable_snd x y) (ae_fst_le_snd_of_steps h)]
    refine le_antisymm (integral_mono_ae (integrable_fst x y) (integrable_snd x y) (ae_fst_le_snd_of_steps h)) ?_
    rwa [← firstMoment_eq_integral_fst, ← firstMoment_eq_integral_snd]
  rw [← map_fst_jointMeasure x y, ← map_snd_jointMeasure x y]
  exact Measure.map_congr eq

theorem step_box_le {x y z : LatticeFiltration L} (h : ∀ a b, x.step a ⊓ y.step b ≤ z.step (a + b)) (c : ℝ) :
    (x ⊞₂ y).step c ≤ z.step c := by
  rw [step_box, z.left c]
  refine iInf₂_mono fun c' _ => iSup_le fun a => ?_
  simpa using h a (c' - a)

theorem distribution_eq_map_add_of_steps_and_moment {x y z : LatticeFiltration L} (h : ∀ a b, x.step a ⊓ y.step b ≤ z.step (a + b))
    (hm : z.firstMoment ≤ x.firstMoment + y.firstMoment) : z.distribution = (jointMeasure x y).map fun p => p.1 + p.2 := by
  rw [← distribution_box, distribution_eq_of_steps_and_moments (step_box_le h) (by rwa [firstMoment_box])]

end LatticeFiltration
end LinearSystems
end

-- Project 11 · P.M95519
section
open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
namespace LinearSystems
namespace LatticeFiltration
open MetricCone
variable {L : Type*} [CompleteValuedLattice L]

private def signedStep (s a : ℝ) : ℝ := (if a ≤ s then 1 else 0) - if a ≤ 0 then 1 else 0

private theorem signedStep_eq_indicator_sub (s : ℝ) : signedStep s = fun a => (Ioc 0 s).indicator 1 a - (Ioc s 0).indicator 1 a := by
  funext a
  simp only [signedStep, indicator, mem_Ioc, Pi.one_apply]
  by_cases h₁ : a ≤ s <;> by_cases h₂ : a ≤ 0 <;> simp [h₁, h₂, not_le.1, not_lt.2]

private theorem abs_signedStep (s a : ℝ) : |signedStep s a| = (Ioc 0 s).indicator 1 a + (Ioc s 0).indicator 1 a := by
  simp only [signedStep, indicator, mem_Ioc, Pi.one_apply]
  by_cases h₁ : a ≤ s <;> by_cases h₂ : a ≤ 0 <;> simp [h₁, h₂, not_le.1, not_lt.2]

private theorem integrable_indicator_Ioc (a b : ℝ) : Integrable ((Ioc a b).indicator (1 : ℝ → ℝ)) :=
  (integrableOn_const measure_Ioc_lt_top.ne).integrable_indicator measurableSet_Ioc

private theorem integral_indicator_Ioc (a b : ℝ) : ∫ t, (Ioc a b).indicator (1 : ℝ → ℝ) t = max (b - a) 0 := by
  rw [integral_indicator_one measurableSet_Ioc, Real.volume_real_Ioc]

private theorem integrable_signedStep (s : ℝ) : Integrable (signedStep s) := by
  rw [signedStep_eq_indicator_sub]; exact (integrable_indicator_Ioc _ _).sub (integrable_indicator_Ioc _ _)

private theorem integral_signedStep (s : ℝ) : ∫ a, signedStep s a = s := by
  rw [signedStep_eq_indicator_sub, integral_sub (integrable_indicator_Ioc _ _) (integrable_indicator_Ioc _ _), integral_indicator_Ioc, integral_indicator_Ioc, sub_zero, zero_sub,
    max_zero_sub_max_neg_zero_eq_self]

private theorem integral_abs_signedStep (s : ℝ) : ∫ a, |signedStep s a| = |s| := by
  simp only [abs_signedStep]
  rw [integral_add (integrable_indicator_Ioc _ _) (integrable_indicator_Ioc _ _), integral_indicator_Ioc, integral_indicator_Ioc, sub_zero, zero_sub,
    max_zero_add_max_neg_zero_eq_abs_self]

private theorem integrable_signedStep_mul_snd (x y : LatticeFiltration L) :
    Integrable (fun q : (ℝ × ℝ) × ℝ => signedStep q.1.1 q.2 * q.1.2) ((jointMeasure x y).prod volume) := by
  have hMeasurable : Measurable fun q : (ℝ × ℝ) × ℝ => signedStep q.1.1 q.2 * q.1.2 := by
    refine Measurable.mul (Measurable.sub ?_ ?_) (by fun_prop)
    · exact Measurable.ite (measurableSet_le measurable_snd (by fun_prop)) measurable_const measurable_const
    · exact Measurable.ite (measurableSet_le measurable_snd measurable_const) measurable_const measurable_const
  refine (integrable_prod_iff hMeasurable.aestronglyMeasurable).2 ⟨.of_forall fun p => (integrable_signedStep p.1).mul_const p.2, ?_⟩
  simp only [Real.norm_eq_abs, abs_mul, integral_mul_const, integral_abs_signedStep]
  simpa only [abs_mul] using (integrable_fst_mul_snd x y).abs

private theorem centered_coneInner_step_eq_integral (x y : LatticeFiltration L) (a : ℝ) :
    coneInner (indicatorFiltration (x.step a)) y - (if a ≤ 0 then y.firstMoment else 0) = ∫ p, signedStep p.1 a * p.2 ∂jointMeasure x y := by
  have int : Integrable (fun p : ℝ × ℝ => if a ≤ p.1 then p.2 else 0) (jointMeasure x y) :=
    ((integrable_snd x y).indicator (measurableSet_le (f := fun _ => a) measurable_const measurable_fst)).congr
      (.of_forall fun p => by simp [indicator])
  rw [coneInner_indicator_step, firstMoment_eq_integral_snd x y]
  split_ifs with h
  · rw [← integral_sub int (integrable_snd x y)]
    exact integral_congr_ae (.of_forall fun p => by simp [signedStep, h, sub_mul])
  · rw [sub_zero]
    exact integral_congr_ae (.of_forall fun p => by simp [signedStep, h])

theorem integrable_centered_inner_step (x y : LatticeFiltration L) :
    Integrable fun a => coneInner (indicatorFiltration (x.step a)) y - if a ≤ 0 then y.firstMoment else 0 := by
  simp only [centered_coneInner_step_eq_integral]
  exact (integrable_signedStep_mul_snd x y).integral_prod_right

theorem coneInner_eq_integral_steps (x y : LatticeFiltration L) : coneInner x y = ∫ a, (coneInner (indicatorFiltration (x.step a)) y - if a ≤ 0 then y.firstMoment else 0) := by
  simp only [centered_coneInner_step_eq_integral]
  rw [← integral_integral_swap (integrable_signedStep_mul_snd x y), coneInner_eq_integral]
  simp only [integral_mul_const, integral_signedStep]

theorem integrable_centered_inf_step (S : L) (x : LatticeFiltration L) :
    Integrable fun a => val (S ⊓ x.step a) - if a ≤ 0 then val S else 0 := by
  simpa only [coneInner_indicator_indicator, firstMoment_indicator, inf_comm S] using integrable_centered_inner_step x (indicatorFiltration S)

theorem coneInner_indicator_eq_integral (S : L) (x : LatticeFiltration L) :
    coneInner (indicatorFiltration S) x = ∫ a, (val (S ⊓ x.step a) - if a ≤ 0 then val S else 0) := by
  simpa only [coneInner_indicator_indicator, firstMoment_indicator, inf_comm S, coneInner_comm x] using coneInner_eq_integral_steps x (indicatorFiltration S)

theorem dist_indicator_sq (S T : L) : dist (indicatorFiltration S) (indicatorFiltration T) ^ 2 = ValuedLattice.latticeDistance S T := by
  rw [dist_sq_eq, coneNorm_indicator_sq, coneNorm_indicator_sq, coneInner_indicator_indicator, ValuedLattice.distance_eq_add_sub_twice_inf]

theorem tendsto_val_step_left (x : LatticeFiltration L) (a : ℝ) :
    Tendsto (fun b => val (x.step b)) (𝓝[<] a) (𝓝 (val (x.step a))) := by
  have lim := tendsto_measure_biInter_gt (μ := x.distribution) (a := -a) (s := fun r => Ici (-r))
    (fun _ _ => measurableSet_Ici.nullMeasurableSet) (fun i j _ h => Ici_subset_Ici.2 (neg_le_neg h))
    ⟨-a + 1, by simp, measure_ne_top _ _⟩
  have e : ⋂ r > -a, Ici (-r) = Ici a := by
    ext s
    simp only [mem_iInter, mem_Ici]
    exact ⟨fun h => le_of_forall_lt_imp_le_of_dense fun b hb => by simpa using h (-b) (neg_lt_neg hb),
      fun h r hr => by linarith⟩
  rw [e] at lim
  have neg : Tendsto (fun b : ℝ => -b) (𝓝[<] a) (𝓝[>] (-a)) := tendsto_neg_nhdsLT
  simpa only [← distribution_Ici, Function.comp_def, neg_neg, Measure.real] using
    ((ENNReal.tendsto_toReal (measure_ne_top _ _)).comp lim).comp neg

theorem tendsto_indicator_step_left (x : LatticeFiltration L) (a : ℝ) :
    Tendsto (fun b => indicatorFiltration (x.step b)) (𝓝[<] a) (𝓝 (indicatorFiltration (x.step a))) := by
  have lim : Tendsto (fun b => √(val (x.step b) - val (x.step a))) (𝓝[<] a) (𝓝 0) := by
    simpa using ((tendsto_val_step_left x a).sub_const (val (x.step a))).sqrt
  refine tendsto_iff_dist_tendsto_zero.2 (lim.congr' ?_)
  filter_upwards [self_mem_nhdsWithin] with b hb
  rw [← ValuedLattice.valDist_of_le (x.anti (le_of_lt hb)), ValuedLattice.valDist_comm, ← dist_indicator_sq, Real.sqrt_sq dist_nonneg]

private theorem eq_zero_of_ae_zero_of_left_limit {f : ℝ → ℝ} (ae : f =ᵐ[volume] 0) {a : ℝ} (cont : Tendsto f (𝓝[<] a) (𝓝 (f a))) :
    f a = 0 := by
  refine tendsto_nhds_unique_of_frequently_eq cont tendsto_const_nhds
    ((nhdsLT_basis a).frequently_iff.2 fun l hl => ?_)
  by_contra! hNoZero
  have := measure_mono_null (s := Ioo l a) (fun b hb => hNoZero b hb) ae
  simp [hl.not_ge] at this

-- The pairing gap has integral zero and is nonnegative at every level.
theorem coneInner_indicator_step_add_of_eq {V y z : LatticeFiltration L} (h : coneInner V (y ⊞₂ z) = coneInner V y + coneInner V z) (a : ℝ) :
    coneInner (indicatorFiltration (V.step a)) (y ⊞₂ z) = coneInner (indicatorFiltration (V.step a)) y + coneInner (indicatorFiltration (V.step a)) z := by
  obtain ⟨centeredPairing, hCentered⟩ : ∃ centeredPairing : LatticeFiltration L → ℝ → ℝ,
      ∀ w b, centeredPairing w b = coneInner (indicatorFiltration (V.step b)) w - if b ≤ 0 then w.firstMoment else 0 := ⟨_, fun _ _ => rfl⟩
  have int : ∀ w, Integrable (centeredPairing w) := fun w => funext (hCentered w) ▸ integrable_centered_inner_step V w
  have eq : ∀ w, ∫ b, centeredPairing w b = coneInner V w := fun w => by simp only [hCentered, ← coneInner_eq_integral_steps]
  have split : ∀ b, centeredPairing (y ⊞₂ z) b - (centeredPairing y b + centeredPairing z b) =
      coneInner (indicatorFiltration (V.step b)) (y ⊞₂ z) - (coneInner (indicatorFiltration (V.step b)) y + coneInner (indicatorFiltration (V.step b)) z) := fun b => by
    simp only [hCentered, firstMoment_box]
    split_ifs <;> ring
  have integrableSum : Integrable fun b => centeredPairing y b + centeredPairing z b := (int y).add (int z)
  have zero : ∫ b, (centeredPairing (y ⊞₂ z) b - (centeredPairing y b + centeredPairing z b)) = 0 := by
    rw [integral_sub (int _) integrableSum, integral_add (int y) (int z), eq, eq, eq, h, sub_self]
  have integrableGap : Integrable fun b => centeredPairing (y ⊞₂ z) b - (centeredPairing y b + centeredPairing z b) := (int _).sub integrableSum
  have ae := (integral_eq_zero_iff_of_nonneg
    (fun b => (sub_nonneg.2 (coneInner_add_le_box _ y z)).trans_eq (split b).symm) integrableGap).1 zero
  have cont : ∀ w : LatticeFiltration L, Tendsto (fun b => coneInner (indicatorFiltration (V.step b)) w) (𝓝[<] a) (𝓝 (coneInner (indicatorFiltration (V.step a)) w)) :=
    fun w => ((continuous_coneInner.comp (Continuous.prodMk_left w)).tendsto _).comp (tendsto_indicator_step_left V a)
  simp only [split] at ae
  exact sub_eq_zero.1 (eq_zero_of_ae_zero_of_left_limit ae ((cont _).sub ((cont y).add (cont z))))

end LatticeFiltration
end LinearSystems
end

-- Project 11 · P.M77897
section
open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
namespace LinearSystems
namespace LatticeFiltration
open MetricCone
variable {L : Type*} [CompleteValuedLattice L]

theorem inf_le_step_box (x y : LatticeFiltration L) (a b : ℝ) : x.step a ⊓ y.step b ≤ (x ⊞₂ y).step (a + b) := by
  rw [step_box]
  exact le_iInf₂ fun c hc => le_iSup_of_le a (inf_le_inf_left _ (y.anti (by linarith [mem_Iio.1 hc])))

theorem eq_of_steps_and_firstMoment_ge {x y : LatticeFiltration L} (h : ∀ a, x.step a ≤ y.step a) (hm : y.firstMoment ≤ x.firstMoment) : x = y := by
  ext a
  exact ValuedLattice.eq_of_le_of_val_le (h a) (by rw [← distribution_Ici, ← distribution_Ici, distribution_eq_of_steps_and_moments h hm])

theorem box_eq_of_steps_and_firstMoment {x y z : LatticeFiltration L} (h : ∀ a b, x.step a ⊓ y.step b ≤ z.step (a + b))
    (hm : z.firstMoment ≤ x.firstMoment + y.firstMoment) : x ⊞₂ y = z :=
  eq_of_steps_and_firstMoment_ge (step_box_le h) (by rwa [firstMoment_box])

-- Compare steps, then use equality of first moments for the reverse inequality.
theorem box_assoc_of_distrib {x y z : LatticeFiltration L} (hd : ∀ (s : Finset ℝ) (c t : ℝ),
      (s.sup fun a => x.step a ⊓ y.step (c - a)) ⊓ z.step t ≤ s.sup fun a => x.step a ⊓ y.step (c - a) ⊓ z.step t) :
    x ⊞₂ y ⊞₂ z = x ⊞₂ (y ⊞₂ z) := by
  refine box_eq_of_steps_and_firstMoment (fun s t => ?_) (by simp only [firstMoment_box, add_assoc, le_refl])
  rw [(x ⊞₂ (y ⊞₂ z)).left]
  refine le_iInf₂ fun c hc => ?_
  have h₁ : (x ⊞₂ y).step s ≤ ⨆ u : Finset ℝ, u.sup fun a => x.step a ⊓ y.step (c - t - a) := by
    rw [step_box]
    refine iInf₂_le_of_le (c - t) (by simpa [sub_lt_iff_lt_add] using hc) (iSup_le fun a => ?_)
    exact le_iSup_of_le {a} (by simp)
  refine (inf_le_inf_right _ h₁).trans ?_
  rw [inf_comm, CompleteValuedLattice.inf_iSup_directed (Monotone.directed_le fun u u' h => Finset.sup_mono h)]
  refine iSup_le fun u => ?_
  rw [inf_comm]
  refine (hd u _ t).trans (Finset.sup_le fun a _ => ?_)
  have h₂ := inf_le_step_box y z (c - t - a) t
  have h₃ := inf_le_step_box x (y ⊞₂ z) a (c - t - a + t)
  rw [show a + (c - t - a + t) = c by ring] at h₃
  rw [inf_assoc]
  exact (inf_le_inf_left _ h₂).trans h₃

theorem tendsto_val_step_atTop (y : LatticeFiltration L) : Tendsto (fun a => val (y.step a)) atTop (𝓝 0) := by
  have := CompleteValuedLattice.tendsto_val_iInf y.anti
  rwa [y.bot, CompleteValuedLattice.val_bot] at this

theorem isFiltration_of_finite_domination {L' J : Type*} [CompleteValuedLattice L'] [Fintype J] (y : J → LatticeFiltration L') {s : ℝ → L} (anti : Antitone s)
    (inc : ∀ a b, a ≤ b → val (s a) - val (s b) ≤ ∑ j, (val ((y j).step a) - val ((y j).step b)))
    (hi : ∀ a, val (s a) ≤ ∑ j, val ((y j).step a))
    (lo : ∀ a, totalValue L - val (s a) ≤ ∑ j, (totalValue L' - val ((y j).step a))) : IsFiltration s := by
  have hValueAnti : Antitone fun a => val (s a) := fun a b h => val_mono (anti h)
  refine ⟨anti, fun a => ?_, ?_, ?_, ?_, ?_⟩
  · refine ValuedLattice.eq_of_le_of_val_le (le_iInf₂ fun b hb => anti (le_of_lt hb)) ?_
    have lim : Tendsto (fun b => val (s a) + ∑ j, (val ((y j).step b) - val ((y j).step a))) (𝓝[<] a)
        (𝓝 (val (s a))) := by
      simpa using (tendsto_finsetSum Finset.univ fun j _ =>
        (tendsto_val_step_left (y j) a).sub_const (val ((y j).step a))).const_add (val (s a))
    refine ge_of_tendsto lim ?_
    filter_upwards [self_mem_nhdsWithin] with b hb
    have := val_mono (iInf₂_le (f := fun b (_ : b ∈ Iio a) => s b) b hb)
    linarith [inc b a (le_of_lt hb)]
  · refine CompleteValuedLattice.eq_top_of_total_le ?_
    have lim : Tendsto (fun n : ℕ => totalValue L - ∑ j, (totalValue L' - val ((y j).step (-n)))) atTop (𝓝 (totalValue L)) := by
      simpa using (tendsto_finsetSum Finset.univ fun j _ =>
        (tendsto_val_step_neg_nat (y j)).const_sub (totalValue L')).const_sub (totalValue L)
    refine le_of_tendsto' lim fun n => ?_
    have := val_mono (le_iSup s (-n))
    linarith [lo (-n)]
  · refine CompleteValuedLattice.eq_bot_of_val_nonpos ?_
    have lim : Tendsto (fun a => ∑ j, val ((y j).step a)) atTop (𝓝 0) := by
      simpa using tendsto_finsetSum Finset.univ fun j _ => tendsto_val_step_atTop (y j)
    exact ge_of_tendsto' lim fun a => (val_mono (iInf_le s a)).trans (hi a)
  · refine Integrable.mono' (integrable_finsetSum Finset.univ fun j _ => (y j).integrablePositive)
      (measurable_id.mul hValueAnti.measurable).aestronglyMeasurable
      (ae_restrict_of_forall_mem measurableSet_Ioi fun a ha => ?_)
    rw [← Finset.mul_sum, Real.norm_of_nonneg (mul_nonneg (le_of_lt ha) (val_nonneg _))]
    exact mul_le_mul_of_nonneg_left (hi a) (le_of_lt ha)
  · refine Integrable.mono' (integrable_finsetSum Finset.univ fun j _ => (y j).integrableNegative).neg
      (measurable_id.mul (measurable_const.sub hValueAnti.measurable)).aestronglyMeasurable
      (ae_restrict_of_forall_mem measurableSet_Iio fun a ha => ?_)
    rw [Pi.neg_apply, ← Finset.mul_sum,
      Real.norm_of_nonpos (mul_nonpos_of_nonpos_of_nonneg (le_of_lt ha) (sub_nonneg.2 (val_le_total _)))]
    exact neg_le_neg (mul_le_mul_of_nonpos_left (lo a) (le_of_lt ha))

theorem firstMoment_eq_integral_steps (x : LatticeFiltration L) : x.firstMoment = ∫ a, (val (x.step a) - if a ≤ 0 then totalValue L else 0) := by
  simpa [indicator_top, coneInner_const, totalValue] using coneInner_indicator_eq_integral ⊤ x

theorem abs_firstMoment_le_of_total_one (hm : totalValue L = 1) (x : LatticeFiltration L) : |x.firstMoment| ≤ coneNorm x := by
  have h := abs_coneInner_le (indicatorFiltration (⊤ : L)) x
  have h₁ : coneNorm (indicatorFiltration (⊤ : L)) = 1 :=
    (sq_eq_sq₀ (coneNorm_nonneg _) zero_le_one).1 (by rw [coneNorm_indicator_sq, one_pow]; exact hm)
  rwa [h₁, indicator_top, coneInner_const, one_mul, one_mul] at h

end LatticeFiltration
end LinearSystems
end

end RationalAbcReading.LocalGeometry
end
