module

public import Mathlib.Analysis.Fourier.AddCircleMulti
public import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Integral.Pi

@[expose] public section

/-!
# Unfolding one Fourier coefficient of a periodization

The coordinate ceilings index disjoint half-open lattice cubes. An integer
Fourier frequency contributes the same phase on every translate of a point.
The absolute integral over the cube partition then justifies exchanging the
periodization sum with the integral.
-/

namespace TorusPeriodizationTeaching

open Complex MeasureTheory

-- project-zeros · P.M89254 · lines 7–13 · adapted
private theorem memLatticeInterval_iff_ceil (k : ℤ) (x : ℝ) :
    x ∈ Set.Ioc (k : ℝ) ((k : ℝ) + 1) ↔ ⌈x⌉ = k + 1 := by
  rw [Int.ceil_eq_iff, Set.mem_Ioc]
  push_cast
  constructor
  · rintro ⟨left, right⟩
    exact ⟨by linarith, right⟩
  · rintro ⟨left, right⟩
    exact ⟨by linarith, right⟩

-- project-zeros · P.M89254 · lines 15–54 · adapted
private theorem integralUnfoldsOverUnitCubes {ι E : Type*} [Fintype ι] [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] (g : (ι → ℝ) → E) (integrable : Integrable g) :
    HasSum (fun k : ι → ℤ ↦ ∫ x in {x : ι → ℝ | ∀ i, x i ∈ Set.Ioc (0 : ℝ) 1},
      g (x + fun i ↦ (k i : ℝ))) (∫ x, g x) := by
  let cube (k : ι → ℤ) : Set (ι → ℝ) :=
    {x | ∀ i, x i ∈ Set.Ioc (k i : ℝ) ((k i : ℝ) + 1)}
  let label (x : ι → ℝ) (i : ι) : ℤ := ⌈x i⌉ - 1
  -- One classification gives both the uniqueness and existence of a cube.
  have cubeMembership (x : ι → ℝ) (k : ι → ℤ) : x ∈ cube k ↔ label x = k := by
    constructor
    · intro hx
      funext i
      have coordinate := (memLatticeInterval_iff_ceil (k i) (x i)).mp (hx i)
      change ⌈x i⌉ - 1 = k i
      omega
    · intro hx i
      have coordinate := congrFun hx i
      change ⌈x i⌉ - 1 = k i at coordinate
      exact (memLatticeInterval_iff_ceil (k i) (x i)).mpr (by omega)
  have disjointCubes : Pairwise (Function.onFun Disjoint cube) := by
    intro k k' distinct
    rw [Function.onFun, Set.disjoint_left]
    intro x hx hx'
    have labelIsK := (cubeMembership x k).mp hx
    have labelIsK' := (cubeMembership x k').mp hx'
    exact distinct (labelIsK.symm.trans labelIsK')
  have coversSpace : (⋃ k, cube k) = Set.univ := by
    ext x
    exact ⟨fun _ => Set.mem_univ _, fun _ =>
      Set.mem_iUnion.mpr ⟨label x, (cubeMembership x (label x)).mpr rfl⟩⟩
  have measurableCube (k : ι → ℤ) : MeasurableSet (cube k) := by
    have productForm : cube k = Set.univ.pi fun i ↦ Set.Ioc (k i : ℝ) ((k i : ℝ) + 1) := by
      ext x
      simp [cube]
    rw [productForm]
    exact MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioc
  have partitionIntegral := hasSum_integral_iUnion measurableCube disjointCubes integrable.integrableOn
  rw [coversSpace, Measure.restrict_univ] at partitionIntegral
  -- Translate the integral on each moving cube back to the same unit cube.
  convert partitionIntegral using 2 with k
  let translate (x : ι → ℝ) := x + fun i ↦ (k i : ℝ)
  have translatedUnitCube : translate ⁻¹' cube k =
      {x : ι → ℝ | ∀ i, x i ∈ Set.Ioc (0 : ℝ) 1} := by
    ext x
    simp only [cube, translate, Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_Ioc, Pi.add_apply]
    constructor
    · intro hx i
      exact ⟨by linarith [(hx i).1], by linarith [(hx i).2]⟩
    · intro hx i
      exact ⟨by linarith [(hx i).1], by linarith [(hx i).2]⟩
  rw [← translatedUnitCube]
  exact (measurePreserving_add_right volume (fun i ↦ (k i : ℝ))).setIntegral_preimage_emb
    (MeasurableEquiv.addRight (fun i ↦ (k i : ℝ))).measurableEmbedding g (cube k)

private noncomputable def negativeFrequencyPhase {ι : Type*} [Fintype ι] (n : ι → ℤ)
    (u : ι → ℝ) : ℂ :=
  exp (-((2 * Real.pi * ∑ i, (n i : ℝ) * u i : ℝ) : ℂ) * I)

-- project-zeros · P.M89254 · lines 84–94 · adapted
private theorem integerShiftPreservesPhase {ι : Type*} [Fintype ι] (n : ι → ℤ)
    (u : ι → ℝ) (k : ι → ℤ) :
    negativeFrequencyPhase n (u + fun i ↦ (k i : ℝ)) = negativeFrequencyPhase n u := by
  unfold negativeFrequencyPhase
  have shiftedExponent :
      -((2 * Real.pi * ∑ i, (n i : ℝ) * (u + fun i ↦ (k i : ℝ)) i : ℝ) : ℂ) * I =
        -((2 * Real.pi * ∑ i, (n i : ℝ) * u i : ℝ) : ℂ) * I +
          ((-(∑ i, n i * k i) : ℤ) : ℂ) * (2 * Real.pi * I) := by
    simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
    push_cast
    ring
  -- The second phase is the exponential of an integral multiple of 2πi.
  rw [shiftedExponent, exp_add, exp_int_mul_two_pi_mul_I, mul_one]

-- project-zeros · P.M89254 · lines 95–104 · adapted
private theorem torusCharacterIsPhase {ι : Type*} [Fintype ι] (n : ι → ℤ) (u : ι → ℝ) :
    UnitAddTorus.mFourier (-n) (fun i ↦ (u i : UnitAddCircle)) = negativeFrequencyPhase n u := by
  unfold negativeFrequencyPhase
  simp only [UnitAddTorus.mFourier, ContinuousMap.coe_mk, Pi.neg_apply, fourier_coe_apply]
  rw [← Complex.exp_sum]
  congr 1
  push_cast
  rw [Finset.mul_sum, ← Finset.sum_neg_distrib, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

-- project-zeros · P.M89254 · lines 56–121 · adapted
theorem fourierCoefficientOfPeriodization {ι : Type*} [Fintype ι] (F : (ι → ℝ) → ℂ)
    (continuousF : Continuous F)
    (C : ℝ) (pointwiseBound : ∀ t, ‖F t‖ ≤ C * ∏ i, ((1 + |t i|) ^ 2)⁻¹)
    (P : UnitAddTorus ι → ℂ)
    (periodizes : ∀ t : ι → ℝ,
      P (fun i ↦ (t i : UnitAddCircle)) = ∑' k : ι → ℤ, F (t + fun i ↦ (k i : ℝ)))
    (n : ι → ℤ) :
    UnitAddTorus.mFourierCoeff P n =
      ∫ u, F u * exp (-((2 * Real.pi * ∑ i, (n i : ℝ) * u i : ℝ) : ℂ) * I) := by
  classical
  let twisted (u : ι → ℝ) : ℂ := F u * negativeFrequencyPhase n u
  change _ = ∫ u, twisted u
  -- First obtain an integrable modulated function, without changing its norm.
  have integrableWeight : Integrable (fun t : ℝ ↦ ((1 + |t|) ^ 2)⁻¹) := by
    have weight := integrable_one_add_norm (E := ℝ) (μ := volume) (r := 2)
      (by norm_num [Module.finrank_self])
    refine weight.congr (Filter.Eventually.of_forall fun t ↦ ?_)
    simp only [Real.norm_eq_abs]
    rw [Real.rpow_neg (by positivity), Real.rpow_two]
  have integrableProduct : Integrable (fun t : ι → ℝ ↦ ∏ i, ((1 + |t i|) ^ 2)⁻¹) :=
    Integrable.fintype_prod (f := fun _ t ↦ ((1 + |t|) ^ 2)⁻¹) (fun _ ↦ integrableWeight)
  have integrableF : Integrable F :=
    (integrableProduct.const_mul C).mono' continuousF.aestronglyMeasurable (ae_of_all _ pointwiseBound)
  have continuousTwisted : Continuous twisted := by
    dsimp only [twisted, negativeFrequencyPhase]
    fun_prop
  have normTwisted (u : ι → ℝ) : ‖twisted u‖ = ‖F u‖ := by
    dsimp only [twisted, negativeFrequencyPhase]
    rw [norm_mul, ← ofReal_neg, norm_exp_ofReal_mul_I, mul_one]
  have integrableTwisted : Integrable twisted :=
    integrableF.norm.mono' continuousTwisted.aestronglyMeasurable (ae_of_all _ fun u ↦ (normTwisted u).le)
  -- Integer shifts preserve the phase, so the Fourier integrand is a periodization too.
  have modulatedSum (x : ι → ℝ) :
      UnitAddTorus.mFourier (-n) (fun i ↦ (x i : UnitAddCircle)) •
          P (fun i ↦ (x i : UnitAddCircle)) =
        ∑' k : ι → ℤ, twisted (x + fun i ↦ (k i : ℝ)) := by
    rw [periodizes, torusCharacterIsPhase, smul_eq_mul, ← tsum_mul_left]
    congr 1
    funext k
    dsimp only [twisted]
    rw [integerShiftPreservesPhase, mul_comm]
  -- Use the cube identity twice: absolute norms justify the interchange, and
  -- the modulated integrals then reassemble into the Euclidean integral.
  let unitCube := {x : ι → ℝ | ∀ i, x i ∈ Set.Ioc (0 : ℝ) 1}
  have integrableTranslate (k : ι → ℤ) :
      IntegrableOn (fun x ↦ twisted (x + fun i ↦ (k i : ℝ))) unitCube :=
    (integrableTwisted.comp_add_right (fun i ↦ (k i : ℝ))).integrableOn
  have summableNormIntegrals :
      Summable (fun k : ι → ℤ ↦ ∫ x in unitCube, ‖twisted (x + fun i ↦ (k i : ℝ))‖) :=
    (integralUnfoldsOverUnitCubes (fun u ↦ ‖twisted u‖) integrableTwisted.norm).summable
  have exchange := (integral_tsum_of_summable_integral_norm integrableTranslate summableNormIntegrals).symm
  have restoredEuclideanIntegral := (integralUnfoldsOverUnitCubes twisted integrableTwisted).tsum_eq
  rw [UnitAddTorus.mFourierCoeff_eq_integral P n 0]
  simp only [Pi.zero_apply, zero_add]
  exact (integral_congr_ae (ae_of_all _ modulatedSum)).trans (exchange.trans restoredEuclideanIntegral)

end TorusPeriodizationTeaching
