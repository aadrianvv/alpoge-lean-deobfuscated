import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.Moments.ComplexMGF
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.MeasureTheory.Measure.Tilted
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Why nonnegative weights determine the full Gaussian law

Suppose every nonnegative combination of a finite family is centered
Gaussian. Write a signed combination as the difference of two
nonnegative ones, U and V. We need the law of U − V.

The marginal Gaussian laws imply finite exponential moments for every
pair of real coefficients. Exponential tilting by U + V then makes the
joint moment generating function analytic along any line through (1,1).
For positive coefficients its value is exp(Q/2), where Q is the second
moment of the combination. Q is a quadratic polynomial, so the identity
continues along the line to arbitrary real coefficients.

The last step identifies the variance as the quadratic form built from
all pairwise second moments. Degenerate Gaussians are allowed.
-/

noncomputable section

namespace RationalAbcReading.LocalGeometry

-- Project 11 · P.M78890
section
open Filter Topology MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal
namespace LinearSystems

theorem le_measureReal_Ici_of_lt (μ : Measure ℝ) [IsFiniteMeasure μ] {t c : ℝ}
    (h : ∀ c' < c, t ≤ μ.real (Ici c')) : t ≤ μ.real (Ici c) := by
  obtain ⟨u, mono, lt, lim⟩ := exists_seq_strictMono_tendsto c
  have inter : ⋂ n, Ici (u n) = Ici c := by
    ext x
    simp only [mem_iInter, mem_Ici]
    exact ⟨fun hx => le_of_tendsto' lim hx, fun hx n => (lt n).le.trans hx⟩
  have conv := tendsto_measure_iInter_atTop (μ := μ) (s := fun n => Ici (u n))
    (fun _ => measurableSet_Ici.nullMeasurableSet) (fun _ _ hmn => Ici_subset_Ici.2 (mono.monotone hmn))
    ⟨0, measure_ne_top _ _⟩
  rw [inter] at conv
  exact ge_of_tendsto' ((ENNReal.tendsto_toReal (measure_ne_top _ _)).comp conv) fun n => h _ (lt n)

theorem measure_ext_of_tail_sandwich {μ ν : Measure ℝ} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ∀ c c', c < c' → μ.real (Ici c') ≤ ν.real (Ici c))
    (h' : ∀ c c', c < c' → ν.real (Ici c') ≤ μ.real (Ici c)) : μ = ν :=
  Measure.ext_of_Ici _ _ fun c => (measureReal_eq_measureReal_iff).1 <| le_antisymm
    (le_measureReal_Ici_of_lt ν fun c' hc => h c' c hc) (le_measureReal_Ici_of_lt μ fun c' hc => h' c' c hc)

theorem map_eq_of_mgf {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] {μ : Measure Ω} {μ' : Measure Ω'}
    [IsProbabilityMeasure μ] [IsFiniteMeasure μ'] {X : Ω → ℝ} {Y : Ω' → ℝ} (hX : Measurable X) (hY : Measurable Y)
    (int : ∀ t, Integrable (fun ω => Real.exp (t * X ω)) μ) (h : mgf X μ = mgf Y μ') : μ.map X = μ'.map Y := by
  have all : integrableExpSet X μ = univ := eq_univ_of_forall int
  refine Measure.ext_of_complexMGF_eq hX.aemeasurable hY.aemeasurable (funext fun z => ?_)
  exact eqOn_complexMGF_of_mgf h (by simp [all])

def pairMGF (ν : Measure (ℝ × ℝ)) (s t : ℝ) : ℝ := ∫ p, Real.exp (s * p.1 + t * p.2) ∂ν

def HasExponentialMoments (ν : Measure (ℝ × ℝ)) : Prop := ∀ s t : ℝ, Integrable (fun p : ℝ × ℝ => Real.exp (s * p.1 + t * p.2)) ν

theorem hasExponentialMoments_of_marginals {ν : Measure (ℝ × ℝ)} (h₁ : ∀ s, Integrable (fun p : ℝ × ℝ => Real.exp (s * p.1)) ν)
    (h₂ : ∀ t, Integrable (fun p : ℝ × ℝ => Real.exp (t * p.2)) ν) : HasExponentialMoments ν := fun s t => by
  refine ((h₁ (2 * s)).add (h₂ (2 * t))).mono' (by fun_prop) (ae_of_all _ fun p => ?_)
  rw [Real.norm_of_nonneg (Real.exp_pos _).le, Pi.add_apply]
  rcases le_total (s * p.1) (t * p.2) with hp | hp
  · exact le_add_of_nonneg_of_le (Real.exp_pos _).le (Real.exp_le_exp.2 (by linarith))
  · exact le_add_of_le_of_nonneg (Real.exp_le_exp.2 (by linarith)) (Real.exp_pos _).le

theorem HasExponentialMoments.analyticOnNhd_pairMGF_line {ν : Measure (ℝ × ℝ)} (h : HasExponentialMoments ν) (u v : ℝ) :
    AnalyticOnNhd ℝ (fun τ => pairMGF ν (1 + τ * u) (1 + τ * v)) univ := by
  have sum : ∀ (τ : ℝ) (p : ℝ × ℝ), (1 * p.1 + 1 * p.2) + τ * (u * p.1 + v * p.2) =
      (1 + τ * u) * p.1 + (1 + τ * v) * p.2 := fun τ p => by ring
  set f : ℝ × ℝ → ℝ := fun p => 1 * p.1 + 1 * p.2 with hf
  have all : integrableExpSet (fun p : ℝ × ℝ => u * p.1 + v * p.2) (ν.tilted f) = univ :=
    eq_univ_of_forall fun τ => (integrable_tilted_iff (h 1 1) _).2 <| by
      simpa only [smul_eq_mul, ← Real.exp_add, sum] using h (1 + τ * u) (1 + τ * v)
  have hAnalytic := analyticOnNhd_mgf (X := fun p : ℝ × ℝ => u * p.1 + v * p.2) (μ := ν.tilted f)
  rw [all, interior_univ] at hAnalytic
  rcases eq_zero_or_neZero ν with rfl | _
  · simpa [pairMGF] using analyticOnNhd_const
  have pos : 0 < ∫ p, Real.exp (f p) ∂ν := integral_exp_pos (h 1 1)
  convert hAnalytic.mul (analyticOnNhd_const (v := ∫ p, Real.exp (f p) ∂ν)) using 2 with τ
  rw [mgf, integral_exp_tilted, div_mul_cancel₀ _ pos.ne']
  simp only [pairMGF, Pi.add_apply, hf, sum]

theorem pairMGF_eq_of_positive_quadrant {ν γ : Measure (ℝ × ℝ)} (hν : HasExponentialMoments ν) (hγ : HasExponentialMoments γ)
    (h : ∀ s > 0, ∀ t > 0, pairMGF ν s t = pairMGF γ s t) (s t : ℝ) : pairMGF ν s t = pairMGF γ s t := by
  have hNearZero : ∀ u : ℝ, ∀ᶠ τ in 𝓝 (0 : ℝ), 0 < 1 + τ * u := fun u =>
    (by fun_prop : Continuous fun τ : ℝ => 1 + τ * u).continuousAt.eventually (lt_mem_nhds (by simp))
  have eq := (hν.analyticOnNhd_pairMGF_line (s - 1) (t - 1)).eq_of_eventuallyEq (hγ.analyticOnNhd_pairMGF_line (s - 1) (t - 1)) (z₀ := 0)
    (((hNearZero (s - 1)).and (hNearZero (t - 1))).mono fun τ hτ => h _ hτ.1 _ hτ.2)
  simpa using congrFun eq 1

theorem measure_ext_of_pairMGF_pos {ν γ : Measure (ℝ × ℝ)} [IsProbabilityMeasure ν] [IsFiniteMeasure γ] (hν : HasExponentialMoments ν)
    (hγ : HasExponentialMoments γ) (h : ∀ s > 0, ∀ t > 0, pairMGF ν s t = pairMGF γ s t) : ν = γ := by
  refine Measure.ext_of_charFunDual (funext fun L => ?_)
  obtain ⟨a, b, form⟩ : ∃ a b : ℝ, ∀ (τ : ℝ) (p : ℝ × ℝ), τ * L p = τ * a * p.1 + τ * b * p.2 := by
    refine ⟨L (1, 0), L (0, 1), fun τ p => ?_⟩
    have : p = p.1 • ((1, 0) : ℝ × ℝ) + p.2 • ((0, 1) : ℝ × ℝ) := by ext <;> simp
    conv_lhs => rw [this, map_add, map_smul, map_smul]
    simp only [smul_eq_mul]; ring
  have law : ν.map L = γ.map L := map_eq_of_mgf L.measurable L.measurable
    (fun τ => by simpa only [form] using hν _ _)
    (funext fun τ => by simpa only [mgf, pairMGF, form] using pairMGF_eq_of_positive_quadrant hν hγ h _ _)
  rw [charFunDual_eq_charFun_map_one, charFunDual_eq_charFun_map_one, law]

def triangularGaussian (p q s : ℝ) : Measure (ℝ × ℝ) :=
  ((gaussianReal 0 1).prod (gaussianReal 0 1)).map fun z => (p * z.1, q * z.1 + s * z.2)

instance instTriangularGaussian (p q s : ℝ) : IsProbabilityMeasure (triangularGaussian p q s) := by
  unfold triangularGaussian; infer_instance

theorem integral_exp_mul_standardGaussian (t : ℝ) : ∫ z, Real.exp (t * z) ∂gaussianReal 0 1 = Real.exp (t ^ 2 / 2) := by
  simpa [mgf] using congrFun (mgf_fun_id_gaussianReal (μ := 0) (v := 1)) t

private theorem exp_triangular (p q s a b : ℝ) (z : ℝ × ℝ) : Real.exp (a * (p * z.1) + b * (q * z.1 + s * z.2)) =
    Real.exp ((a * p + b * q) * z.1) * Real.exp (b * s * z.2) := by
  rw [← Real.exp_add]; congr 1; ring

theorem hasExponentialMoments_triangularGaussian (p q s : ℝ) : HasExponentialMoments (triangularGaussian p q s) := fun a b => by
  rw [triangularGaussian, integrable_map_measure (by fun_prop) (by fun_prop)]
  simpa only [Function.comp_def, exp_triangular] using
    (integrable_exp_mul_gaussianReal (a * p + b * q)).mul_prod (integrable_exp_mul_gaussianReal (b * s))

theorem pairMGF_triangularGaussian (p q s a b : ℝ) :
    pairMGF (triangularGaussian p q s) a b = Real.exp (((a * p + b * q) ^ 2 + (b * s) ^ 2) / 2) := by
  rw [pairMGF, triangularGaussian, integral_map (by fun_prop) (by fun_prop)]
  simp only [exp_triangular]
  rw [integral_prod_mul (fun x => Real.exp ((a * p + b * q) * x)) fun x => Real.exp (b * s * x),
    integral_exp_mul_standardGaussian, integral_exp_mul_standardGaussian, ← Real.exp_add, add_div]

end LinearSystems
end

-- Project 11 · P.M01807
section
open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
namespace LinearSystems.Coordinates.GaussianLaws

theorem integral_sq_gaussian (v : ℝ≥0) : ∫ t, t ^ 2 ∂gaussianReal 0 v = v := by
  have var := variance_fun_id_gaussianReal (μ := 0) (v := v)
  rw [variance_eq_integral measurable_id'.aemeasurable] at var
  simpa using var

theorem gaussian_map_scale (σ : ℝ) : gaussianReal 0 (σ ^ 2).toNNReal = (gaussianReal 0 1).map (σ * ·) := by
  rw [gaussianReal_map_const_mul, mul_zero, mul_one]
  congr 1
  exact NNReal.eq (Real.coe_toNNReal _ (sq_nonneg σ))

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

section One
variable {X : Ω → ℝ} {v : ℝ≥0} (hX : Measurable X) (h : μ.map X = gaussianReal 0 v)
include hX h

theorem memLp_of_gaussian : MemLp X 2 μ := by
  have := memLp_id_gaussianReal (μ := 0) (v := v) 2
  rw [← h] at this
  exact this.comp_of_map hX.aemeasurable

theorem integral_sq_of_gaussian : ∫ ω, X ω ^ 2 ∂μ = v := by
  rw [← integral_sq_gaussian, ← h, integral_map hX.aemeasurable (by fun_prop)]

theorem integrable_exp_mul_of_gaussian (t : ℝ) : Integrable (fun ω => Real.exp (t * X ω)) μ := by
  have := integrable_exp_mul_gaussianReal (μ := 0) (v := v) t
  rw [← h] at this
  exact this.comp_measurable hX

theorem integral_exp_of_gaussian : ∫ ω, Real.exp (X ω) ∂μ = Real.exp ((∫ ω, X ω ^ 2 ∂μ) / 2) := by
  have := congrFun (mgf_id_gaussianReal (μ := 0) (v := v)) 1
  rw [← h, mgf_id_map hX.aemeasurable] at this
  simpa [mgf, integral_sq_of_gaussian hX h] using this

end One

theorem integral_sq_sum {ι : Type*} [Fintype ι] {X : ι → Ω → ℝ} (h : ∀ i, MemLp (X i) 2 μ) (c : ι → ℝ) :
    ∫ ω, (∑ i, c i * X i ω) ^ 2 ∂μ = ∑ i, ∑ k, c i * c k * ∫ ω, X i ω * X k ω ∂μ := by
  have int : ∀ i k, Integrable (fun ω => c i * c k * (X i ω * X k ω)) μ :=
    fun i k => ((h i).integrable_mul (h k)).const_mul _
  simp only [← integral_const_mul]
  simp only [← integral_finsetSum _ fun k _ => int _ k]
  rw [← integral_finsetSum _ fun i _ => integrable_finsetSum _ fun k _ => int i k]
  refine integral_congr_ae (.of_forall fun ω => ?_)
  simp only [sq, Finset.sum_mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => by ring

theorem gaussian_pair_of_nonnegative (ν : Measure (ℝ × ℝ)) [IsProbabilityMeasure ν]
    (h : ∀ a b : ℝ≥0, ∃ v : ℝ≥0, ν.map (fun p => (a : ℝ) * p.1 + b * p.2) = gaussianReal 0 v) (s t : ℝ) :
    ∃ v : ℝ≥0, ν.map (fun p => s * p.1 + t * p.2) = gaussianReal 0 v := by
  obtain ⟨v₁, fst⟩ := h 1 0
  obtain ⟨v₂, snd⟩ := h 0 1
  simp only [NNReal.coe_one, NNReal.coe_zero, one_mul, zero_mul, add_zero, zero_add] at fst snd
  have all : HasExponentialMoments ν :=
    hasExponentialMoments_of_marginals (integrable_exp_mul_of_gaussian measurable_fst fst) (integrable_exp_mul_of_gaussian measurable_snd snd)
  have m₁ := memLp_of_gaussian measurable_fst fst
  have m₂ := memLp_of_gaussian measurable_snd snd
  set Q : ℝ → ℝ → ℝ := fun s t => ∫ p, (s * p.1 + t * p.2) ^ 2 ∂ν with hQ
  have form : ∀ s t, Q s t = s ^ 2 * v₁ + 2 * s * t * ∫ p, p.1 * p.2 ∂ν + t ^ 2 * v₂ := fun s t => by
    have i₁ := m₁.integrable_sq.const_mul (s ^ 2)
    have i₂ : Integrable (fun p : ℝ × ℝ => 2 * s * t * (p.1 * p.2)) ν := (m₁.integrable_mul m₂).const_mul _
    have i₁₂ : Integrable (fun p : ℝ × ℝ => s ^ 2 * p.1 ^ 2 + 2 * s * t * (p.1 * p.2)) ν := i₁.add i₂
    have i₃ := m₂.integrable_sq.const_mul (t ^ 2)
    rw [← integral_sq_of_gaussian measurable_fst fst, ← integral_sq_of_gaussian measurable_snd snd, ← integral_const_mul,
      ← integral_const_mul, ← integral_const_mul, ← integral_add i₁ i₂, ← integral_add i₁₂ i₃]
    exact integral_congr_ae (.of_forall fun p => by ring)
  have mgfPositive : ∀ s > 0, ∀ t > 0, pairMGF ν s t = Real.exp (Q s t / 2) := fun s hs t ht => by
    obtain ⟨v, hLaw⟩ := h ⟨s, hs.le⟩ ⟨t, ht.le⟩
    exact integral_exp_of_gaussian (by fun_prop) hLaw
  have mgfEverywhere : ∀ s t, pairMGF ν s t = Real.exp (Q s t / 2) := fun s t => by
    have hNearZero : ∀ u : ℝ, ∀ᶠ τ in 𝓝 (0 : ℝ), 0 < 1 + τ * u := fun u =>
      (by fun_prop : Continuous fun τ : ℝ => 1 + τ * u).continuousAt.eventually (lt_mem_nhds (by simp))
    have hAnalytic : AnalyticOnNhd ℝ (fun τ => Real.exp (Q (1 + τ * (s - 1)) (1 + τ * (t - 1)) / 2)) Set.univ := by
      simp only [form]
      intro τ _
      fun_prop
    have eq := (all.analyticOnNhd_pairMGF_line (s - 1) (t - 1)).eq_of_eventuallyEq hAnalytic (z₀ := 0)
      (((hNearZero (s - 1)).and (hNearZero (t - 1))).mono fun τ hτ => mgfPositive _ hτ.1 _ hτ.2)
    simpa using congrFun eq 1
  have line : ∀ (τ : ℝ) (p : ℝ × ℝ), τ * (s * p.1 + t * p.2) = τ * s * p.1 + τ * t * p.2 := fun τ p => by ring
  have nonneg : 0 ≤ Q s t := integral_nonneg fun _ => sq_nonneg _
  refine ⟨(Q s t).toNNReal, ?_⟩
  rw [← Measure.map_id (μ := gaussianReal 0 _)]
  refine map_eq_of_mgf (by fun_prop) measurable_id (fun τ => by simpa only [line] using all _ _) ?_
  funext τ
  rw [mgf_id_gaussianReal, mgf]
  simp only [line]
  refine (mgfEverywhere _ _).trans (congrArg Real.exp ?_)
  rw [Real.coe_toNNReal _ nonneg, form, form]
  ring

variable [IsProbabilityMeasure μ] {ι : Type*} [Fintype ι] {X : ι → Ω → ℝ} (hX : ∀ i, Measurable (X i))
  (h : ∀ a : ι → ℝ≥0, ∃ v : ℝ≥0, μ.map (fun ω => ∑ i, (a i : ℝ) * X i ω) = gaussianReal 0 v)
include hX h

theorem exists_gaussian_of_nonnegative (c : ι → ℝ) : ∃ v : ℝ≥0, μ.map (fun ω => ∑ i, c i * X i ω) = gaussianReal 0 v := by
  let pair : Ω → ℝ × ℝ := fun ω => (∑ i, ((c i).toNNReal : ℝ) * X i ω, ∑ i, ((-c i).toNNReal : ℝ) * X i ω)
  have hMeasurable : Measurable pair := by fun_prop
  have cone : ∀ a b : ℝ≥0, ∃ v : ℝ≥0,
      (μ.map pair).map (fun p => (a : ℝ) * p.1 + b * p.2) = gaussianReal 0 v := fun a b => by
    refine (h fun i => a * (c i).toNNReal + b * (-c i).toNNReal).imp fun v hLaw => ?_
    rw [← hLaw, Measure.map_map (by fun_prop) hMeasurable]
    congr 1
    funext ω
    simp only [pair, Function.comp, Finset.mul_sum, ← Finset.sum_add_distrib, NNReal.coe_add, NNReal.coe_mul]
    exact Finset.sum_congr rfl fun i _ => by ring
  refine (gaussian_pair_of_nonnegative (μ.map pair) cone 1 (-1)).imp fun v hLaw => ?_
  rw [← hLaw, Measure.map_map (by fun_prop) hMeasurable]
  congr 1
  funext ω
  simp only [pair, Function.comp, Finset.mul_sum, ← Finset.sum_add_distrib, Real.coe_toNNReal']
  refine Finset.sum_congr rfl fun i _ => ?_
  conv_lhs => rw [← max_zero_sub_max_neg_zero_eq_self (c i)]
  ring

theorem gaussian_linear_combination (c : ι → ℝ) : μ.map (fun ω => ∑ i, c i * X i ω) =
    gaussianReal 0 (∑ i, ∑ k, c i * c k * ∫ ω, X i ω * X k ω ∂μ).toNNReal := by
  classical
  have sq : ∀ i, MemLp (X i) 2 μ := fun i => by
    obtain ⟨v, hLaw⟩ := exists_gaussian_of_nonnegative hX h (Pi.single i 1)
    simp only [Pi.single_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at hLaw
    exact memLp_of_gaussian (hX i) hLaw
  obtain ⟨v, hLaw⟩ := exists_gaussian_of_nonnegative hX h c
  rw [← integral_sq_sum sq, integral_sq_of_gaussian (by fun_prop) hLaw, Real.toNNReal_coe, hLaw]

end LinearSystems.Coordinates.GaussianLaws
end

end RationalAbcReading.LocalGeometry

end
