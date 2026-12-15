import RationalAbc.LocalEstimate.GaussianData
import RationalAbc.LocalEstimate.JointCells
import RationalAbc.LocalEstimate.GaussianCombinations
import RationalAbc.GaussianHeight

/-!
# Coupling a family of cell coordinates with a further filtration

Realize each coordinate x j by an L² function on the common cell model.
A further filtration z whose steps split over every cell gives a joint
measure on the coordinates and one extra real variable. Its mass on
E × [a,∞) is the value of the intersection of the cell of E with the
a-step of z.

Assume that every nonnegative combination of z and the x j, formed by
the indicated cone operations, is centered Gaussian. To see this
property on the joint measure, lift the finite weighted sum of the
coordinates to L² first. Add the extra variable using the joint law of
this lift and z. The signed combination theorem now applies to the
index type Option J, with none representing the extra variable.

Covariances are cone inner products. Orthogonality gives a product law.
The last proof treats an opposite pair by changing the sign in L².
The finite sum here reuses the right fold ShiftedBoxEstimate.coneSum.
-/

noncomputable section
namespace RationalAbcReading.LocalGeometry

open MeasureTheory ProbabilityTheory RationalAbcReading.Lifts
open MetricCone

-- Project 11 · P.M79179 · lines 32–33
namespace LinearSystems.Sampling
def EvenMomentBound {L : Type} [CompleteValuedLattice L] (x : LatticeFiltration L) : Prop := ∀ k : ℕ, Integrable (fun t : ℝ => t ^ (2 * k)) x.distribution ∧
  ∫ t, t ^ (2 * k) ∂x.distribution ≤ (Nat.doubleFactorial (2 * k - 1) : ℝ) * coneNorm x ^ (2 * k)
end LinearSystems.Sampling

end RationalAbcReading.LocalGeometry
end

noncomputable section
namespace RationalAbcReading.LocalGeometry
open RationalAbcReading.Lifts RationalAbcReading.Preliminary.GaussianHeight

-- Project 11 · P.M30217
section
open MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
namespace LinearSystems.Coordinates
open MetricCone

theorem gaussian_linear_combination {ι : Type} [Fintype ι] (μ : Measure (ι → ℝ)) [IsProbabilityMeasure μ]
    (h : ∀ a : ι → ℝ≥0, ∃ v : ℝ≥0, μ.map (fun x => ∑ i, (a i : ℝ) * x i) = gaussianReal 0 v) (c : ι → ℝ) :
    μ.map (fun x => ∑ i, c i * x i) = gaussianReal 0 (∑ i, ∑ k, c i * c k * ∫ x, x i * x k ∂μ).toNNReal :=
  GaussianLaws.gaussian_linear_combination (X := fun i (x : ι → ℝ) => x i) measurable_pi_apply h c

theorem measure_eq_pi_gaussian_of_projections {ι : Type} [Fintype ι] (μ : Measure (ι → ℝ)) [IsProbabilityMeasure μ] (v : ι → ℝ≥0)
    (h : ∀ c : ι → ℝ, μ.map (fun x => ∑ i, c i * x i) = gaussianReal 0 (∑ i, (c i ^ 2).toNNReal * v i)) :
    μ = Measure.pi fun i => gaussianReal 0 (v i) := by
  classical
  refine Measure.ext_of_charFunDual (funext fun φ => ?_)
  set c : ι → ℝ := fun i => φ (Pi.single i 1) with hc
  have form : ⇑φ = fun x => ∑ i, c i * x i := funext fun x => by
    conv_lhs => rw [pi_eq_sum_univ' x]
    simp only [map_sum, _root_.map_smul, smul_eq_mul, hc, mul_comm]
  have single : ∀ i, ⇑(φ.comp (.single ℝ (fun _ => ℝ) i)) = (c i * ·) := fun i => funext fun t => by
    simp [form, Pi.single_apply]
  rw [charFunDual_pi]
  simp only [charFunDual_eq_charFun_map_one, single, gaussianReal_map_const_mul]
  rw [form, h]
  simp only [charFun_gaussianReal, ← Complex.exp_sum]
  congr 1
  simp [Finset.sum_div, Real.coe_toNNReal _ (sq_nonneg _)]

variable {L : Type} [CompleteValuedLattice L]

theorem CenteredGaussian.of_law {y : LatticeFiltration L} {v : ℝ≥0} (h : y.distribution = gaussianReal 0 v) : CenteredGaussian y := by
  rw [CenteredGaussian, LatticeFiltration.coneNorm_sq_eq_integral, h, GaussianLaws.integral_sq_gaussian, Real.toNNReal_coe]
theorem CenteredGaussian.no_atoms {y : LatticeFiltration L} (h : CenteredGaussian y) (h0 : y ≠ 0) (a : ℝ) : y.distribution {a} = 0 := by
  have pos : 0 < coneNorm y ^ 2 := pow_pos ((coneNorm_nonneg y).lt_of_ne' (mt coneNorm_eq_zero.1 h0)) 2
  have := nullSingletonClass_gaussianReal (μ := 0) (Real.toNNReal_pos.2 pos).ne'
  rw [h, measure_singleton]
theorem CenteredGaussian.totalValue {y : LatticeFiltration L} (h : CenteredGaussian y) : totalValue L = 1 := by
  rw [← LatticeFiltration.distribution_univ y, h, probReal_univ]
theorem CenteredGaussian.evenMomentBound {y : LatticeFiltration L} (h : CenteredGaussian y) : Sampling.EvenMomentBound y := fun k => by
  rw [h, GaussianLaws.gaussian_map_scale, integrable_map_measure (by fun_prop) (by fun_prop),
    integral_map (by fun_prop) (by fun_prop)]
  simp only [Function.comp_def, mul_pow, integral_const_mul, standard_normal_even_moment]
  exact ⟨(integrable_standard_normal_power _).const_mul _, (mul_comm _ _).le⟩

section Cells
variable {Ω : Type} [MeasurableSpace Ω] (C : MeasureLattice Ω L)

private theorem levelFiltration_sum {J : Type} (s : Finset J) (g : J → Lp ℝ 2 C.ν) :
    C.levelFiltration (∑ j ∈ s, g j) = ShiftedBoxEstimate.coneSum s fun j => C.levelFiltration (g j) := by
  rw [ShiftedBoxEstimate.coneSum, ← Finset.sum_map_toList]
  induction s.toList with
  | nil => exact C.levelFiltration_zero
  | cons j l ih => rw [List.map_cons, List.sum_cons, C.levelFiltration_add, ih, List.map_cons, List.foldr_cons]

private theorem isProbabilityMeasure_of_totalValue (h : totalValue L = 1) : IsProbabilityMeasure C.ν :=
  isProbabilityMeasure_iff_real.2 (by rw [← C.valCell _ .univ, C.cellUniv]; exact h)

variable {C} {z : LatticeFiltration L} {μ : Measure (Ω × ℝ)} [IsFiniteMeasure μ]
  (hRect : ∀ E a, MeasurableSet E → μ.real (E ×ˢ Set.Ici a) = val (C.cell E ⊓ z.step a))
  {g : Lp ℝ 2 C.ν} {g' : Ω → ℝ} (hg : Measurable g') (eg : g =ᵐ[C.ν] g')
include hRect hg eg

private theorem jointMeasure_of_cell_rectangles : LatticeFiltration.jointMeasure (C.levelFiltration g) z = μ.map fun q => (g' q.1, q.2) :=
  LatticeFiltration.jointMeasure_unique _ _ fun a b => by
    rw [map_measureReal_apply (by fun_prop) (measurableSet_Ici.prod measurableSet_Ici), C.step_levelFiltration g hg eg]
    exact hRect _ _ (hg measurableSet_Ici)

private theorem distribution_shifted_sum (b : ℝ≥0) : (b • z ⊞₂ C.levelFiltration g).distribution = μ.map fun q => g' q.1 + b * q.2 := by
  have scale := LatticeFiltration.jointMeasure_scale 1 b (C.levelFiltration g) z
  rw [LatticeFiltration.scale_one, ← LatticeFiltration.smul_eq_scale, jointMeasure_of_cell_rectangles hRect hg eg, Measure.map_map (by fun_prop) (by fun_prop)] at scale
  rw [box_comm, LatticeFiltration.distribution_box, scale, Measure.map_map (by fun_prop) (by fun_prop)]
  simp only [Function.comp_def, NNReal.coe_one, one_mul]

end Cells

section WeightedCoordinates
variable {J : Type} [Fintype J] (C : MeasureLattice (J → ℝ) L) {x : J → LatticeFiltration L} {f : J → Lp ℝ 2 C.ν}
  (hf : ∀ j, f j =ᵐ[C.ν] fun q => q j) (hx : ∀ j, C.levelFiltration (f j) = x j)
include hf hx

private theorem exists_weighted_coordinate (a : J → ℝ≥0) : ∃ g : Lp ℝ 2 C.ν, (g =ᵐ[C.ν] fun q => ∑ j, (a j : ℝ) * q j) ∧
    C.levelFiltration g = ShiftedBoxEstimate.coneSum Finset.univ fun j => a j • x j := by
  refine ⟨∑ j, (a j : ℝ) • f j, ?_, by simp only [levelFiltration_sum, C.levelFiltration_smul, hx]⟩
  have term : ∀ j, ⇑((a j : ℝ) • f j) =ᵐ[C.ν] fun q => (a j : ℝ) * q j :=
    fun j => (Lp.coeFn_smul _ _).trans ((hf j).const_smul (a j : ℝ))
  filter_upwards [Lp.coeFn_finsetSum Finset.univ fun j => (a j : ℝ) • f j, ae_all_iff.2 term] with q sum hq
  rw [sum, Finset.sum_apply]
  exact Finset.sum_congr rfl fun j _ => hq j

omit [Fintype J] in
private theorem integral_mul_coordinate (j k : J) : ∫ q, q j * q k ∂C.ν = coneInner (x j) (x k) := by
  rw [← hx, ← hx, LatticeFiltration.coneInner_eq_integral, C.jointMeasure_levelFiltration, Measure.map_congr ((hf j).prodMk (hf k)),
    integral_map (by fun_prop) (by fun_prop)]

end WeightedCoordinates

theorem exists_gaussian_coupling {J : Type} [Fintype J] (C : MeasureLattice (J → ℝ) L) {x : J → LatticeFiltration L} {f : J → Lp ℝ 2 C.ν}
    (hf : ∀ j, f j =ᵐ[C.ν] fun q => q j) (hx : ∀ j, C.levelFiltration (f j) = x j) {z : LatticeFiltration L} (hz : ∀ a, C.RespectsCells (z.step a))
    (h : ∀ (a : J → ℝ≥0) (b : ℝ≥0), CenteredGaussian (b • z ⊞₂ ShiftedBoxEstimate.coneSum Finset.univ fun j => a j • x j)) :
    ∃ μ : Measure ((J → ℝ) × ℝ), IsProbabilityMeasure μ ∧ μ.map Prod.fst = C.ν ∧
      (∀ E a, MeasurableSet E → μ.real (E ×ˢ Set.Ici a) = val (C.cell E ⊓ z.step a)) ∧
      ∀ (c : J → ℝ) (b : ℝ), μ.map (fun q => ∑ j, c j * q.1 j + b * q.2) = gaussianReal 0
        (∑ j, ∑ k, c j * c k * coneInner (x j) (x k) + 2 * b * ∑ j, c j * coneInner (x j) z + b ^ 2 * coneNorm z ^ 2).toNNReal := by
  obtain ⟨μ, _, fst, snd, hRect, -⟩ := C.exists_joint_extension hz
  have hProbability : IsProbabilityMeasure μ := isProbabilityMeasure_iff_real.2 (by
    rw [← (h 0 0).totalValue, ← LatticeFiltration.distribution_univ z, ← snd, map_measureReal_apply measurable_snd .univ, Set.preimage_univ])
  refine ⟨μ, hProbability, fst, hRect, fun c b => ?_⟩
  let X : Option J → (J → ℝ) × ℝ → ℝ := fun i q => i.elim q.2 q.1
  have hMeasurable : ∀ i, Measurable (X i) := by rintro (_ | j) <;> simp only [X, Option.elim] <;> fun_prop
  have cone : ∀ a : Option J → ℝ≥0, ∃ v : ℝ≥0, μ.map (fun q => ∑ i, (a i : ℝ) * X i q) = gaussianReal 0 v := by
    intro a
    obtain ⟨g, eg, levelFiltration⟩ := exists_weighted_coordinate C hf hx fun j => a (some j)
    have normal := h (fun j => a (some j)) (a none)
    rw [CenteredGaussian, ← levelFiltration, distribution_shifted_sum hRect (by fun_prop) eg] at normal
    exact ⟨_, by simpa only [Fintype.sum_option, X, Option.elim, add_comm] using normal⟩
  have hXX : ∀ j k, ∫ q, q.1 j * q.1 k ∂μ = coneInner (x j) (x k) := fun j k => by
    rw [← integral_mul_coordinate C hf hx, ← fst, integral_map (by fun_prop) (by fun_prop)]
  have xz : ∀ j, ∫ q, q.1 j * q.2 ∂μ = coneInner (x j) z := fun j => by
    rw [← hx, LatticeFiltration.coneInner_eq_integral, jointMeasure_of_cell_rectangles hRect (measurable_pi_apply j) (hf j), integral_map (by fun_prop) (by fun_prop)]
  have hZX : ∀ j, ∫ q, q.2 * q.1 j ∂μ = coneInner (x j) z := fun j => by simpa only [mul_comm] using xz j
  have hZZ : ∫ q, q.2 * q.2 ∂μ = coneNorm z ^ 2 := by
    rw [LatticeFiltration.coneNorm_sq_eq_integral, ← snd, integral_map (by fun_prop) (by fun_prop)]
    simp only [sq]
  have law := GaussianLaws.gaussian_linear_combination hMeasurable cone fun i => i.elim b c
  simp only [Fintype.sum_option, X, Option.elim, hXX, xz, hZX, hZZ, Finset.sum_add_distrib] at law
  simp only [add_comm (∑ j, c j * _) (b * _)]
  rw [law]
  congr 2
  simp only [mul_comm (c _) b, mul_assoc, ← Finset.mul_sum]
  ring

theorem measure_eq_pi_of_orthogonal {J : Type} [Fintype J] (C : MeasureLattice (J → ℝ) L) {x : J → LatticeFiltration L} {f : J → Lp ℝ 2 C.ν}
    (hf : ∀ j, f j =ᵐ[C.ν] fun q => q j) (hx : ∀ j, C.levelFiltration (f j) = x j)
    (h : ∀ a : J → ℝ≥0, CenteredGaussian (ShiftedBoxEstimate.coneSum Finset.univ fun j => a j • x j))
    (orthogonal : ∀ j k, j ≠ k → coneInner (x j) (x k) = 0) :
    C.ν = Measure.pi fun j => gaussianReal 0 (coneNorm (x j) ^ 2).toNNReal := by
  have := isProbabilityMeasure_of_totalValue C (h 0).totalValue
  refine measure_eq_pi_gaussian_of_projections _ _ fun c => (gaussian_linear_combination C.ν (fun a => ?_) c).trans ?_
  · obtain ⟨g, eg, levelFiltration⟩ := exists_weighted_coordinate C hf hx a
    have normal := h a
    rw [CenteredGaussian, ← levelFiltration, C.distribution_levelFiltration, Measure.map_congr eg] at normal
    exact ⟨_, normal⟩
  · have diag : ∀ j, ∑ k, c j * c k * coneInner (x j) (x k) = c j ^ 2 * coneNorm (x j) ^ 2 := fun j => by
      rw [Finset.sum_eq_single_of_mem j (Finset.mem_univ j) fun k _ hk => by rw [orthogonal j k hk.symm, mul_zero],
        coneInner_self, ← sq]
    simp only [integral_mul_coordinate C hf hx, diag, ← Real.toNNReal_mul (sq_nonneg _)]
    rw [Real.toNNReal_sum_of_nonneg fun j _ => by positivity]

theorem gaussian_box_smul_opposite {V V' z : LatticeFiltration L} (o : LatticeFiltration.IsOpposite V V') (k : LatticeFiltration.CancelsOnSteps V V' z)
    (h : ∀ a b : ℝ≥0, CenteredGaussian (a • z ⊞₂ b • V)) (c : ℝ≥0) : CenteredGaussian (z ⊞₂ c • V') := by
  have comm : LatticeFiltration.OrthogonalPairs (fun _ : Unit => V) fun _ => V' := ⟨fun _ => o, fun _ _ => ⟨o.cancels_left, o.cancels_right⟩⟩
  obtain ⟨C, coord, hSplit⟩ := comm.exists_joint_cells
  obtain ⟨f, hfRep, levelFiltration, hNegLevel⟩ := LatticeFiltration.exists_coordinate_Lp C coord ()
  obtain ⟨μ, _, -, hRect, law⟩ := exists_gaussian_coupling C (x := fun _ => V) (f := fun _ => f) (fun _ => hfRep) (fun _ => levelFiltration)
    (fun a => hSplit _ fun _ => k a) fun a b => by simpa [ShiftedBoxEstimate.coneSum] using h b (a ())
  have eg : ⇑((c : ℝ) • -f) =ᵐ[C.ν] fun q => ∑ j, -(c : ℝ) * q j := by
    filter_upwards [Lp.coeFn_smul (c : ℝ) (-f), Lp.coeFn_neg f, hfRep] with q h₁ h₂ h₃
    rw [h₁, Pi.smul_apply, h₂, Pi.neg_apply, h₃]
    simp
  have box := distribution_shifted_sum hRect (by fun_prop) eg 1
  rw [one_smul, C.levelFiltration_smul, hNegLevel] at box
  exact .of_law (box.trans (law (fun _ => -c) _))

end LinearSystems.Coordinates
end

end RationalAbcReading.LocalGeometry
end
