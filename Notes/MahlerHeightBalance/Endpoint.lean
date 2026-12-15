module

public import P.Consequences.P.PowerfulValuesAndPolynomialRigidity
import P.Consequences.F.FieldDiscriminantFromGeneratorHouse
import P.Consequences.M.MahlerMeasureFromRootHeights
import P.Vojta.G.GrowthIterationAndJumpClosure
import Notes.MahlerHeightBalance.Proof
import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra

/-!
Project 05, P.M92478, lines 18–202. The exact conditional theorem is
replayed by supplying the inputs to the already separated final height
balance. All statements about square runs after this theorem stay out.
-/

@[expose] public section

namespace MahlerHeightBalanceTeaching

open NumberField Module Polynomial IntermediateField
open StatementData (ht)
open ArithmeticResults ArithmeticResults.HomogeneousMap ArithmeticResults.PolynomialGrowth3
open ArithmeticCore.V.Vojta

-- P.M92478:18–24, w021136.
private theorem complexRootHeightNonneg (z : ℂ) : 0 ≤ algebraicComplexHeight z := by
  unfold algebraicComplexHeight
  split_ifs with algebraic
  · have : FiniteDimensional ℚ ℚ⟮z⟯ := adjoin.finiteDimensional algebraic.isIntegral
    have : NumberField ℚ⟮z⟯ := ⟨⟩
    exact div_nonneg (Height.zero_le_logHeight₁ (AdjoinSimple.gen ℚ z)) (Nat.cast_nonneg _)
  · exact le_rfl

-- P.M92478:26–31, w309570. Factor out the actual root once.
private theorem leadingNormMulRootLeMahler {p : ℂ[X]} {z : ℂ} (root : p.IsRoot z) :
    ‖p.leadingCoeff‖ * ‖z‖ ≤ p.mahlerMeasure := by
  obtain ⟨q, rfl⟩ := dvd_iff_isRoot.mpr root
  rw [leadingCoeff_mul, leadingCoeff_X_sub_C, one_mul, mahlerMeasure_mul, mahlerMeasure_X_sub_C,
    mul_comm (max 1 ‖z‖)]
  exact mul_le_mul (leadingCoeff_le_mahlerMeasure q) (le_max_right _ _)
    (norm_nonneg _) (mahlerMeasure_nonneg q)

-- P.M92478:51–73, w902679. Record the iteration at which each real
-- input of the later logarithmic calculation is available.
private theorem mahlerBudgetFitsGrowthLift {G G' : ℕ → ℕ} (lift : Lift G G') (r : ℕ) :
    6 * (r * ((r + 1) * r ^ 2)) + 6 ≤ G' r ∧
      3 ^ ((r + 1) * r ^ 2 * (r.factorial + r ^ 2 +
        G (6 * (r * ((r + 1) * r ^ 2)) + 6 + r))) ≤ G' r := by
  let K := (r + 1) * r ^ 2
  let J := 6 * (r * K) + 6
  change J ≤ G' r ∧ 3 ^ (K * (r.factorial + r ^ 2 + G (J + r))) ≤ G' r
  have good := lift.1
  have base : r + 2 ≤ G^[2] r := good.add_le_iterate 2 r
  have fixedConstant : 6 ≤ G^[2] r :=
    (by decide : 6 ≤ 1000).trans (good.thousand_le_iterate r)
  have square : r ^ 2 ≤ G^[3] r := good.twice_pow_le (by omega) (by omega)
  have factor : K ≤ G^[4] r :=
    good.val_prod_le_add (good.up (i := 2) (by omega) (by decide)) square
  have sizeProduct : r * K ≤ G^[5] r :=
    good.val_prod_le_add (good.up (i := 2) (by omega) (by decide)) factor
  have sampleProduct : 6 * (r * K) ≤ G^[6] r :=
    good.val_prod_le_add (good.up fixedConstant (by decide)) sizeProduct
  have sampleCount : J ≤ G^[7] r :=
    good.val_add_le sampleProduct (good.up fixedConstant (by decide))
  have inputIndex : J + r ≤ G^[8] r :=
    good.val_add_le sampleCount (good.up (i := 2) (by omega) (by decide))
  have evaluationCost : G (J + r) ≤ G^[9] r := good.growth_le_step inputIndex
  have factorialCost : r.factorial + r ^ 2 ≤ G^[4] r :=
    good.val_add_le (good.factorial_le_growth (by omega)) square
  have additiveCost : r.factorial + r ^ 2 + G (J + r) ≤ G^[10] r :=
    good.val_add_le (good.up factorialCost (by decide)) evaluationCost
  have exponentCost : K * (r.factorial + r ^ 2 + G (J + r)) ≤ G^[11] r :=
    good.val_prod_le_add (good.up factor (by decide)) additiveCost
  have powerCost : 3 ^ (K * (r.factorial + r ^ 2 + G (J + r))) ≤ G^[12] r :=
    good.twice_pow_le (good.up (i := 2) (by omega) (by decide)) exponentCost
  exact ⟨lift.le sampleCount (by decide), lift.le powerCost (by decide)⟩

-- Extract the common rational-polynomial witness from P.M92478:93–100.
private theorem integralRootAndDegree {f : ℤ[X]} (fNonzero : f ≠ 0) {z : ℂ}
    (root : aeval z f = 0) : IsIntegral ℚ z ∧ (minpoly ℚ z).natDegree ≤ f.natDegree := by
  let rationalImage := f.map (algebraMap ℤ ℚ)
  have nonzero : rationalImage ≠ 0 :=
    (Polynomial.map_ne_zero_iff (algebraMap ℤ ℚ).injective_int).2 fNonzero
  have stillRoot : aeval z rationalImage = 0 := by
    rwa [aeval_map_algebraMap]
  refine ⟨(show IsAlgebraic ℚ z from ⟨rationalImage, nonzero, stillRoot⟩).isIntegral, ?_⟩
  calc
    (minpoly ℚ z).natDegree ≤ rationalImage.natDegree :=
      natDegree_le_of_dvd (minpoly.dvd ℚ z stillRoot) nonzero
    _ = f.natDegree := natDegree_map_eq_of_injective (algebraMap ℤ ℚ).injective_int f

-- P.M92478:130–141. The scaled generator generates the same field:
-- it contains the original generator after multiplication by 1/a.
private theorem nonzeroIntegerScaleGenerates {β : ℂ} (integral : IsIntegral ℚ β)
    {a : ℤ} (nonzero : a ≠ 0) :
    adjoin ℚ ({a • AdjoinSimple.gen ℚ β} : Set ℚ⟮β⟯) = ⊤ := by
  let x := AdjoinSimple.gen ℚ β
  let generated := adjoin ℚ ({a • x} : Set ℚ⟮β⟯)
  have inverseIn : ((a : ℚ⟮β⟯))⁻¹ ∈ generated :=
    inv_mem (intCast_mem generated a)
  have scaledIn : a • x ∈ generated := mem_adjoin_simple_self ℚ (a • x)
  have cancel : ((a : ℚ⟮β⟯))⁻¹ * (a • x) = x := by
    rw [zsmul_eq_mul, ← mul_assoc, inv_mul_cancel₀ (Int.cast_ne_zero.2 nonzero), one_mul]
  have xIn : x ∈ generated := cancel ▸ mul_mem inverseIn scaledIn
  have originalGenerates : adjoin ℚ ({x} : Set ℚ⟮β⟯) = ⊤ := by
    apply IntermediateField.adjoin_eq_top_of_algebra
    rw [show x = (adjoin.powerBasis integral).gen by
      exact (adjoin.powerBasis_gen integral).symm]
    exact (adjoin.powerBasis integral).adjoin_gen_eq_top
  apply top_unique
  rw [← originalGenerates]
  exact adjoin_simple_le_iff.2 xIn

/-- Original conditional endpoint, P.M92478, lines 75–202 (`w566174`).
The growth lift and the restricted root-height bound are hypotheses. -/
theorem deriveMahlerBoundFromRootHeights : MahlerBoundFromRootHeights := by
  intro G G' lift restrictedHeight r f c primitive degreeBound discrNonzero multiplierNonzero
    multiplierDividesFactorial powerfulValues
  let J := 6 * (r * ((r + 1) * r ^ 2)) + 6
  let N := (r + 1) * r ^ 2 * (r.factorial + r ^ 2 + G (J + r))
  obtain ⟨windowFits, powerFits⟩ : J ≤ G' r ∧ 3 ^ N ≤ G' r := mahlerBudgetFitsGrowthLift lift r
  let P := f.map (Int.castRingHom ℂ)
  have fNonzero : f ≠ 0 := primitive.ne_zero
  have pNonzero : P ≠ 0 := (Polynomial.map_ne_zero_iff (Int.castRingHom ℂ).injective_int).2 fNonzero
  have measurePos := mahlerMeasure_pos_of_ne_zero pNonzero
  have rootHeightEstimate := log_mahler_le_root_height_bound f primitive fNonzero

  rcases P.roots.empty_or_exists_mem with rootsEmpty | ⟨firstRoot, firstRootMem⟩
  · -- The sum is empty; it is enough that the growth bound is at least one.
    have logNonpos : Real.log P.mahlerMeasure ≤ 0 := by
      change Real.log P.mahlerMeasure ≤
        ((f.natDegree : ℝ) + 1) *
          (P.roots.map (fun z => ((minpoly ℚ z).natDegree : ℝ) * algebraicComplexHeight z)).sum
        at rootHeightEstimate
      simpa only [rootsEmpty, Multiset.map_zero, Multiset.sum_zero, mul_zero] using rootHeightEstimate
    have measureLeOne := (Real.log_nonpos_iff measurePos.le).mp logNonpos
    have growthAtLeastOne : 1 ≤ G' r := (Nat.one_le_pow N 3 (by decide)).trans powerFits
    exact measureLeOne.trans (by exact_mod_cast growthAtLeastOne)

  have rootIff (z : ℂ) : z ∈ P.roots ↔ aeval z f = 0 := by
    rw [mem_roots pNonzero, IsRoot, ← eval_map_algebraMap, algebraMap_int_eq]
  obtain ⟨β, βMem, maxHeight⟩ := P.roots.toFinset.exists_max_image algebraicComplexHeight
    ⟨firstRoot, Multiset.mem_toFinset.2 firstRootMem⟩
  have βZero := (rootIff β).mp (Multiset.mem_toFinset.1 βMem)
  obtain ⟨βIntegral, βDegree⟩ := integralRootAndDegree fNonzero βZero
  have : FiniteDimensional ℚ ℚ⟮β⟯ := adjoin.finiteDimensional βIntegral
  have : NumberField ℚ⟮β⟯ := ⟨⟩
  let x := AdjoinSimple.gen ℚ β
  have xDefinition : x = AdjoinSimple.gen ℚ β := rfl
  have heightEq : ht x = algebraicComplexHeight β := by
    have βAlgebraic : IsAlgebraic ℚ β := βIntegral.isAlgebraic
    simp only [x, algebraicComplexHeight, βAlgebraic, ↓reduceDIte]

  have evalInEmbedding (φ : ℚ⟮β⟯ →+* ℂ) (y : ℚ⟮β⟯) :
      aeval (φ y) f = φ (aeval y f) :=
    aeval_algHom_apply φ.toIntAlgHom y f
  have generatorZero : aeval x f = 0 := by
    apply FaithfulSMul.algebraMap_injective ℚ⟮β⟯ ℂ
    rw [← evalInEmbedding, xDefinition, AdjoinSimple.algebraMap_gen ℚ β, βZero, map_zero]
  have fieldDegreeBound : finrank ℚ ℚ⟮β⟯ ≤ f.natDegree := by
    rw [adjoin.finrank βIntegral]
    exact βDegree

  -- A largest root height controls the weighted sum of every root occurrence.
  let weightedHeight := fun z : ℂ => ((minpoly ℚ z).natDegree : ℝ) * algebraicComplexHeight z
  have termBound (z : ℂ) (mem : z ∈ P.roots) :
      weightedHeight z ≤ (r : ℝ) * algebraicComplexHeight β := by
    have rootDegree := (integralRootAndDegree fNonzero ((rootIff z).mp mem)).2
    exact mul_le_mul (by exact_mod_cast rootDegree.trans degreeBound)
      (maxHeight z (Multiset.mem_toFinset.2 mem)) (complexRootHeightNonneg z) (Nat.cast_nonneg _)
  have rootCount : (P.roots.card : ℝ) ≤ r := by
    exact_mod_cast (card_roots' P).trans (natDegree_map_le.trans degreeBound)
  have sumBound : (P.roots.map weightedHeight).sum ≤
      (r : ℝ) * ((r : ℝ) * algebraicComplexHeight β) := by
    calc
      (P.roots.map weightedHeight).sum ≤
          (P.roots.map weightedHeight).card • ((r : ℝ) * algebraicComplexHeight β) :=
        Multiset.sum_le_card_nsmul _ _ (Multiset.forall_mem_map_iff.2 termBound)
      _ ≤ (r : ℝ) * ((r : ℝ) * algebraicComplexHeight β) := by
        rw [nsmul_eq_mul, Multiset.card_map]
        exact mul_le_mul_of_nonneg_right rootCount
          (mul_nonneg (Nat.cast_nonneg _) (complexRootHeightNonneg β))
  have measureByHeight : Real.log P.mahlerMeasure ≤ (r + 1) * (r : ℝ)^2 * ht x := by
    rw [heightEq]
    calc
      Real.log P.mahlerMeasure ≤
          ((f.natDegree : ℝ) + 1) * (P.roots.map weightedHeight).sum := rootHeightEstimate
      _ ≤ ((r : ℝ) + 1) * ((r : ℝ) * ((r : ℝ) * algebraicComplexHeight β)) :=
        mul_le_mul (add_le_add (by exact_mod_cast degreeBound) le_rfl) sumBound
          (Multiset.sum_nonneg fun _ m => by
            obtain ⟨z, _, rfl⟩ := Multiset.mem_map.mp m
            exact mul_nonneg (Nat.cast_nonneg _) (complexRootHeightNonneg z)) (by positivity)
      _ = _ := by ring

  -- The leading coefficient makes x integral. Multiplying by this nonzero
  -- integer preserves its field of definition and bounds all conjugates.
  have leadingNonzero : f.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.2 fNonzero
  have leadingCast : P.leadingCoeff = (f.leadingCoeff : ℂ) :=
    leadingCoeff_map_of_injective (Int.castRingHom ℂ).injective_int f
  have leadingNorm : ‖P.leadingCoeff‖ = |(f.leadingCoeff : ℝ)| := by
    rw [leadingCast, ← Complex.ofReal_intCast, Complex.norm_real, Real.norm_eq_abs]
  have measureAtLeastOne : 1 ≤ P.mahlerMeasure :=
    (by exact_mod_cast Int.one_le_abs leadingNonzero : 1 ≤ |(f.leadingCoeff : ℝ)|).trans
      (leadingNorm ▸ leadingCoeff_le_mahlerMeasure P)
  have fieldDiscrBound := log_discr_le_of_generator_house ℚ⟮β⟯
    (f.leadingCoeff • x) P.mahlerMeasure measureAtLeastOne
    (isIntegral_leadingCoeff_smul f x generatorZero)
    (nonzeroIntegerScaleGenerates βIntegral leadingNonzero) (fun φ => by
      have imageRoot : P.IsRoot (φ x) := (mem_roots pNonzero).mp
        ((rootIff _).2 (by rw [evalInEmbedding, generatorZero, map_zero]))
      rw [map_zsmul, zsmul_eq_mul, norm_mul, Complex.norm_intCast, ← leadingNorm]
      exact leadingNormMulRootLeMahler imageRoot)

  have multiplierProductNonzero : c * f.leadingCoeff * f.discr ≠ 0 :=
    mul_ne_zero (mul_ne_zero multiplierNonzero leadingNonzero) discrNonzero
  have rootBalance := restrictedHeight (J + r) J ℚ⟮β⟯ (by omega) (by omega) f x
    (c * f.leadingCoeff * f.discr) multiplierProductNonzero
    (Dvd.intro_left c (mul_assoc _ _ _).symm) generatorZero
    (fun i inside => powerfulValues i (inside.trans_le windowFits))

  exact finishMahlerHeightBalance r f c β G G' fNonzero degreeBound fieldDegreeBound
    multiplierNonzero discrNonzero multiplierDividesFactorial fieldDiscrBound rootBalance
    measureByHeight powerFits

end MahlerHeightBalanceTeaching
