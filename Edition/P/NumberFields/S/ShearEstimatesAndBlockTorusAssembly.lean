/- Reading edition
Derives torus action estimates from column compatibility using shears and combines them
with Witt translation and embedded coordinate hypotheses to obtain block torus
approximation.
-/

import P.NumberFields.T.TwoCoordinateLevelCompatibility
import P.NumberFields.W.WittFrameComponentAssembly
import P.NumberFields.C.CoordinateGradingsAndPrimeFiltrations

section

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields.AuxiliaryEstimates
open AuxiliaryTheory AuxiliaryTheory.EffectiveMixedShimuraModelForm MetricCone AuxiliaryTheory.CoordinateModels ArithmeticCore.NumberFields
open AuxiliaryTheory.PrimeCoordinates (PrimeFieldClosure LevelVector LinearGroup basisVector ResidueClosureModel WeightedSupportSystem Core)

open ResidueBasisFrames in
theorem preliminary_estimates_of_level_bounds : StandardPairCompatibilityReduction := by
  intro lim hIteratedJumpAckermannBound levels hAffineReduction2 p _ _ W _ D S U lam m hU hI ok o ho ξ compositeMap ι coordHeightBlock c t hξ hXi hReductionBound
      hoff hunif
  by_cases hc : o + 1 ≤ c ∨ t = 0
  · refine hIteratedJumpAckermannBound p W D S U lam m hU hI ok o ho ξ compositeMap hξ hXi _ _ hunif (is_frame_pair_row3 _) fun k => ?_
    cases k
    · exact ⟨1, by simp [pairRow]⟩
    · refine ⟨0, ?_⟩
      simp only [pairRow, Matrix.of_apply, ite_true, Int.cast_zero, sub_zero]
      rcases hc with hc | hc
      · exact dvd_mul_of_dvd_left (pow_dvd_pow _ hc) _
      · simp [hc]
  push Not at hc
  obtain ⟨hc, ht⟩ := hc
  have hcLe : c ≤ o := Nat.lt_succ_iff.1 hc
  set u : (PrimeFieldClosure p)ˣ := Units.mk0 t ht
  set X := coordForm ι (basisVector 1 : LevelVector p m)
  set V := shearedPair coordHeightBlock X 0 with hV
  set V' : Bool → SampleDomain → ZMod (p ^ (o + 1)) := fun b ω => PrimeCoordinates.reduce2 p (o + 1) (V b ω) with hV'
  set e : Unit × Fin (m + 1) → ℝ≥0 := Pi.single ((), ⟨o, ho⟩) 1
  set e' : Unit × Fin (o + 1) → ℝ≥0 := Pi.single ((), Fin.last o) 1 with hOneLeE4
  set initialMatrix : Matrix Unit Bool (ResidueClosureWittVectors p) := pairRow ((p : ResidueClosureWittVectors p) ^ c) with hw0
  have hUniform : Uniform2 fun ω b => V' b ω := nondegenerate_coord_reduction hunif (k := fun _ => o + 1) fun _ => by omega
  obtain ⟨⟨N, hN, hNLeft, hNRight⟩, N', hN', hNPrimeLeft, hNPrimeRight⟩ :=
    levels p W D S U lam m hU hI ok o ho ξ compositeMap ι coordHeightBlock hξ hXi hReductionBound hoff hunif
  obtain ⟨C, hC⟩ := hAffineReduction2 p W D S U lam m hU hI ok o ho ι c u coordHeightBlock N N' hcLe hReductionBound hunif hNLeft hNRight
      hNPrimeLeft hNPrimeRight
  have hint : compositeMap V' initialMatrix e' = ξ V initialMatrix e :=
    hIteratedJumpAckermannBound p W D S U lam m hU hI ok o ho ξ compositeMap hξ hXi V initialMatrix hunif (is_frame_pair_row3 _) fun k => by
      cases k
      · exact ⟨1, by simp [hw0, pairRow]⟩
      · exact ⟨(p : ℤ) ^ c, by simp [hw0, pairRow]⟩
  have hy : compositeMap V' initialMatrix e' = S.G (indicatorWeight U) (o + 1) (o + 1)
      (fun ω => PrimeCoordinates.reduce2 p (o + 1) (coordHeightBlock ω + (p : ZMod (p ^ (m + 1))) ^ c * X ω)) := by
    set L : Bool → ℤ := fun b => if b then (p : ℤ) ^ c else 1 with hL
    have hLFalse : L false = 1 := rfl
    have hMatrixEq9 : (Matrix.of fun (_ : Unit) β => ((L β : ℤ) : ResidueClosureWittVectors p)) = initialMatrix := by
      ext _ b
      cases b <;> simp [hL, hw0, pairRow]
    have hY := ComponentAssembly.nondegenerate_integer_combination hUniform L hLFalse
    rw [← hMatrixEq9, ComponentAssembly.combination_law_unit_row hXi.2 hUniform L hLFalse, hOneLeE4, S.weightedGeneratorSum_single ok.pf hY,
        Fin.val_last]
    congr 1
    funext ω
    have hle : o + 1 ≤ m + 1 := by omega
    simp only [Fintype.sum_bool, hL, hV', hV, shearedPair, ite_true, Bool.false_eq_true, ite_false,
        zero_mul, add_zero,
      Int.cast_one, one_mul, Int.cast_pow, Int.cast_natCast]
    rw [PrimeCoordinates.reduce_add hle, PrimeCoordinates.reduce_mul hle, PrimeCoordinates.reduce_eq_castHom hle (_ ^ c), map_pow,
        map_natCast]
    ring
  have htu : ((u : (PrimeFieldClosure p)ˣ) : PrimeFieldClosure p) = t := rfl
  have hx : HasGeometricApproximation p (fun D => unitAction2 (N.tor p D (inverseFrobeniusUnit D u)) • S.G (indicatorWeight U) (o + 1) (o + 1)
      (fun ω => PrimeCoordinates.reduce2 p (o + 1) (coordHeightBlock ω + (p : ZMod (p ^ (m + 1))) ^ c * X ω)))
      (ξ V (pairRow ((p : ResidueClosureWittVectors p) ^ c * WittVector.teichmuller p t)) e) := by
    have h : HasGeometricApproximation p (fun D => unitAction2 (N.tor p D (inverseFrobeniusUnit D u)) • ξ V initialMatrix e)
        (ξ V (scaleWittColumn true u initialMatrix) e) :=
      hN.2 initialMatrix e u (is_frame_pair_row3 _)
    have hTrueEq : scaleWittColumn true u initialMatrix = pairRow ((p : ResidueClosureWittVectors p) ^ c * WittVector.teichmuller p t) := by
      ext _ b
      cases b <;> simp [scaleWittColumn, hw0, pairRow, htu, mul_comm]
    rw [hTrueEq, ← hint, hy] at h
    exact h
  have hx' : HasGeometricApproximation p (fun D => unitAction2 (N'.tor p D (inverseFrobeniusUnit D u⁻¹)) • S.G (indicatorWeight U)
      (o + 1) (o + 1)
      (fun ω => PrimeCoordinates.reduce2 p (o + 1) (coordHeightBlock ω + (p : ZMod (p ^ (m + 1))) ^ c * X ω)))
      (compositeMap V' (pairRow ((p : ResidueClosureWittVectors p) ^ c * WittVector.teichmuller p t)) e') := by
    have h : HasGeometricApproximation p (fun D => unitAction2 (N'.tor p D (inverseFrobeniusUnit D u⁻¹)) • compositeMap V' initialMatrix e')
        (compositeMap V' (scaleWittColumn false u⁻¹ initialMatrix) e') :=
      hN'.2 initialMatrix e' u⁻¹ (is_frame_pair_row3 _)
    have hfr : IsFrame2 (scaleWittColumn false u⁻¹ initialMatrix) := by
      refine linearIndependent_unique_iff.2 fun h0 => ?_
      have := congrFun h0 false
      simp [scaleWittColumn, hw0, pairRow, htu, ht] at this
    have hunit : compositeMap V' (Matrix.of fun α l =>
        WittVector.teichmuller p t * scaleWittColumn false u⁻¹ initialMatrix α l) e' =
        compositeMap V' (scaleWittColumn false u⁻¹ initialMatrix) e' := hXi.2.unit V' (scaleWittColumn false u⁻¹ initialMatrix) e'
            (fun _ => WittVector.teichmuller p t) hUniform hfr
      fun _ => (Ne.isUnit ht).map (WittVector.teichmuller p)
    have hMatrixEq9 : (Matrix.of fun α l => WittVector.teichmuller p t * scaleWittColumn false u⁻¹ initialMatrix α l) =
        pairRow ((p : ResidueClosureWittVectors p) ^ c * WittVector.teichmuller p t) := by
      ext _ b
      cases b
      · simp [scaleWittColumn, hw0, pairRow, htu, ← map_mul, mul_inv_cancel₀ ht]
      · simp [scaleWittColumn, hw0, pairRow, mul_comm]
    rw [← hunit, hMatrixEq9, hy] at h
    exact h
  exact ComponentAssembly.limit_eq_of_controlled_approx lim hx' hx ⟨C, hC⟩

end ArithmeticCore.NumberFields.AuxiliaryEstimates

end

end

section

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields.AuxiliaryEstimates
open AuxiliaryTheory AuxiliaryTheory.EffectiveMixedShimuraModelForm MetricCone AuxiliaryTheory.CoordinateModels ArithmeticCore.NumberFields
open AuxiliaryTheory.PrimeCoordinates (PrimeFieldClosure LevelVector LinearGroup basisVector ResidueClosureModel WeightedSupportSystem Core)

def AffineTorusApproximationReduction : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : ResidueClosureModel p) (n : ℕ) (ζ : PrimePowerCombination W n)
      (ξ : WittFrameCombination W n) (κ : ℝ)
    (Z X : SampleDomain → ZMod (p ^ n)) (L : ZMod (p ^ n) → GradingRep W.M), WittFrameCombinationLaws ζ ξ κ → WittFrameBaseLaws ζ ξ →
    Uniform2 (fun ω b => shearedPair Z X 0 b ω) → (∀ z, ColumnTorusCompatibility ζ ξ (shearedPair Z X z) false (L z)) →
    AffineTorusApproximation ξ (shearedPair Z X 0) L

def TorusPairApproximationOfShears : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : ResidueClosureModel p) (n : ℕ) (ζ : PrimePowerCombination W n) (ξ : WittFrameCombination W n)
    (V : Bool → SampleDomain → ZMod (p ^ n)) (L : ZMod (p ^ n) → GradingRep W.M), p ≠ 2 → WittFrameBaseLaws ζ ξ →
    Uniform2 (fun ω b => V b ω) → AffineTorusApproximation ξ V L → TorusTranslationApproximation ξ V L

def WittTranslationApproximation : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : ResidueClosureModel p) (m : ℕ) (ζ : PrimePowerCombination W (m + 1))
      (ξ : WittFrameCombination W (m + 1))
    (V : Bool → SampleDomain → ZMod (p ^ (m + 1))) (L : ZMod (p ^ (m + 1)) → GradingRep W.M), WittFrameBaseLaws ζ ξ →
    Uniform2 (fun ω b => V b ω) → TorusTranslationApproximation ξ V L → ∀ (z y : ResidueClosureWittVectors p) (a : Unit × Fin (m + 1) → ℝ≥0),
      ∃ c : ℝ, ∀ᶠ D in atTop, ∀ x : ResidueClosureWittVectors p, (WittVector.frobenius)^[D + m] x = z →
        ControlledApprox (unitAction2 (wittTorusProduct L D x) • ξ V (pairRow y) a) (ξ V (pairRow (y + z)) a) (c / (p : ℝ) ^ D)

def EmbeddedCoordPairCompatibility : Prop := ForAllAdmissibleSchemes fun {p} _ _ {W} _ S U lam o =>
  ∀ (ξ : WittFrameCombination W (o + 1)) (ι : ℕ ↪ ℕ) (Ω : FiniteRankModel.{0} (PrimeFieldClosure p))
      (X : TorusOrbits o Ω (logInner p (indicatorWeight U) (indicatorWeight U)))
    (φ : Ω.toSubmoduleModel.Hom W.M.toSubmoduleModel) (hφ : FiniteRankModel.PreservesDim φ), IsAdmissibleFrameCombination S U lam o ξ →
    (∀ N, isTame N → FiniteRankModel.mapFiltration φ (hφ Unit) (X.ζ N) = S.extendedRep (indicatorWeight U) lam ι N) →
    Uniform2 (fun ω b => shearedPair (coordForm ι (basisVector 0 : LevelVector p o)) (coordForm ι (basisVector 1 : LevelVector p o)) 0 b ω) ∧
    ∀ z, ColumnTorusCompatibility (S.trivial_of_quartic_vanish (indicatorWeight U) (o + 1)) ξ
        (shearedPair (coordForm ι (basisVector 0 : LevelVector p o)) (coordForm ι (basisVector 1 : LevelVector p o)) z) false
      ((X.slopeGrading z).map hφ)

def EmbeddedPairLastDigitAgreement : Prop := ForAllAdmissibleSchemes fun {p} _ _ {W} _ S U lam o =>
  ∀ (ξ : WittFrameCombination W (o + 1)) (ι : ℕ ↪ ℕ) (Ω : FiniteRankModel.{0} (PrimeFieldClosure p))
      (X : TorusOrbits o Ω (logInner p (indicatorWeight U) (indicatorWeight U)))
    (φ : Ω.toSubmoduleModel.Hom W.M.toSubmoduleModel) (hφ : FiniteRankModel.PreservesDim φ), IsAdmissibleFrameCombination S U lam o ξ →
    (∀ N, isTame N → FiniteRankModel.mapFiltration φ (hφ Unit) (X.ζ N) = S.extendedRep (indicatorWeight U) lam ι N) →
    ((X.slopeGrading 0).map hφ).up =
      ξ (shearedPair (coordForm ι (basisVector 0 : LevelVector p o)) (coordForm ι (basisVector 1 : LevelVector p o)) 0) (pairRow 0)
          (Pi.single ((), Fin.last o) 1)

def BlockTorusOfUniformModels : Prop := ForAllAdmissibleSchemes fun {p} _ _ _ _ S U lam m =>
  (∀ o, ∃ compositeMap, IsAdmissibleFrameCombination S U lam o compositeMap) → (RowLevelCompatibility S U lam m fun _ => True) →
      WittProductLineApproximation S U lam →
    ∀ ξ, IsAdmissibleFrameCombination S U lam m ξ → blockTorusApproximation (S.trivial_of_quartic_vanish (indicatorWeight U) (m + 1)) ξ (logInner p (indicatorWeight U) (indicatorWeight U))

end ArithmeticCore.NumberFields.AuxiliaryEstimates

end

end

section

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields.AuxiliaryEstimates
open AuxiliaryTheory AuxiliaryTheory.EffectiveMixedShimuraModelForm MetricCone AuxiliaryTheory.CoordinateModels ArithmeticCore.NumberFields
open AuxiliaryTheory.PrimeCoordinates (PrimeFieldClosure LevelVector LinearGroup basisVector ResidueClosureModel WeightedSupportSystem Core)

theorem uniform_models_of_witt_translation (hAffineReduction2 : AffineTorusApproximationReduction) (hTorusPair : TorusPairApproximationOfShears)
    (product : WittTranslationApproximation) (levels : EmbeddedCoordPairCompatibility) (base : EmbeddedPairLastDigitAgreement) :
    ForAllAdmissibleSchemes fun S U lam _ => WittProductLineApproximation S U lam := by
  intro p _ _ W _ Dg S U lam _ hU hI ok o ξ ι Ω X φ hφ hξ e z
  have odd : p ≠ 2 := by have := S.hScaledBound8; omega
  obtain ⟨hLevelInput, hLevelAux⟩ := levels p W Dg S U lam o hU hI ok ξ ι Ω X φ hφ hξ e
  have T := hAffineReduction2 p W (o + 1) _ ξ _ (coordForm ι (basisVector 0 : LevelVector p o)) (coordForm ι (basisVector 1 : LevelVector p o))
      (fun y => (X.slopeGrading y).map hφ)
    hξ.2 hξ.1.1 hLevelInput hLevelAux
  have hNextLevel := hTorusPair p W (o + 1) _ ξ _ _ odd hξ.1.1 hLevelInput T
  obtain ⟨c, hc⟩ := product p W o _ ξ _ _ hξ.1.1 hLevelInput hNextLevel z 0 (Pi.single ((), Fin.last o) 1)
  refine ⟨c, hc.mono fun M hM x hx => ?_⟩
  rw [base p W Dg S U lam o hU hI ok ξ ι Ω X φ hφ hξ e]
  simpa using hM x hx

theorem block_torus_of_translation_estimates (hAffineReduction2 : AffineTorusApproximationReduction) (hTorusPair : TorusPairApproximationOfShears)
    (product : WittTranslationApproximation) (levels : EmbeddedCoordPairCompatibility) (base : EmbeddedPairLastDigitAgreement)
    (hMain44 : BlockTorusOfUniformModels) :
    BlockTorusOfLevelCompatibility := by
  intro p _ _ W _ Dg S U lam m hU hI ok full agree ξ hξ
  exact hMain44 p W Dg S U lam m hU hI ok full agree
    (uniform_models_of_witt_translation hAffineReduction2 hTorusPair product levels base p W Dg S U lam m hU hI ok) ξ hξ

end ArithmeticCore.NumberFields.AuxiliaryEstimates

end

end

section

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields.AuxiliaryEstimates
open AuxiliaryTheory AuxiliaryTheory.EffectiveMixedShimuraModelForm MetricCone AuxiliaryTheory.CoordinateModels ArithmeticCore.NumberFields
open AuxiliaryTheory.PrimeCoordinates (PrimeFieldClosure LevelVector LinearGroup basisVector ResidueClosureModel WeightedSupportSystem Core)

namespace AffineTorusApproximationReduction

variable {p : ℕ} [Fact p.Prime] [NeZero p] {n : ℕ}

def pairShearMatrix (r : ℤ) : Matrix Bool Bool ℤ :=
  Matrix.of fun α β => if α then (if β then 1 else 0) else (if β then r else 1)

omit [Fact p.Prime] in
theorem shearedPair_eq_matrix_transform (Z X : SampleDomain → ZMod (p ^ n)) (z : ZMod (p ^ n)) :
    shearedPair Z X z = fun α ω => ∑ β, ((pairShearMatrix (z.val : ℤ) α β : ℤ) : ZMod (p ^ n)) * shearedPair Z
        X 0 β ω := by
  funext α ω
  cases α <;> simp [shearedPair, pairShearMatrix]
  ring

omit [Fact p.Prime] in
theorem nondegenerate_pair_of_nondegenerate_zero {Z X : SampleDomain → ZMod (p ^ n)} (h : Uniform2 fun ω b => shearedPair Z X 0 b ω)
    (z : ZMod (p ^ n)) :
    Uniform2 fun ω b => shearedPair Z X z b ω :=
  h.of_same_fibers fun ω ω' => by
    simp only [funext_iff, Bool.forall_bool, shearedPair, zero_mul, add_zero, Bool.false_eq_true,
        ite_false, ite_true]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨by rw [h1, h2], h2⟩
    · rintro ⟨h1, h2⟩
      exact ⟨by rw [h2] at h1; exact add_right_cancel h1, h2⟩

omit [NeZero p] in
theorem is_frame_of_coeff_zero_pivots {w : Matrix Unit Bool (ResidueClosureWittVectors p)} (h : (w () false).coeff 0 ≠ 0) :
    IsFrame2 w := by
  refine linearIndependent_unique_iff.2 fun h0 => h ?_
  simpa using congrFun h0 false

omit [NeZero p] in
theorem is_frame_pair_row3 (y : ResidueClosureWittVectors p) : IsFrame2 (pairRow y) :=
  is_frame_of_coeff_zero_pivots (by simp [pairRow])

omit [NeZero p] in
theorem residueBasisMatrix_mul_pairShear (r : ℤ) (s : ResidueClosureWittVectors p) :
    pairRow s * (pairShearMatrix r).map (Int.cast : ℤ → ResidueClosureWittVectors p) = pairRow ((r : ResidueClosureWittVectors p) + s) := by
  refine Matrix.ext fun α β => ?_
  cases β <;> simp [Matrix.mul_apply, pairRow, pairShearMatrix]
  ring

end AffineTorusApproximationReduction

open AffineTorusApproximationReduction in
theorem affine_torus_approx_of_column_compat : AffineTorusApproximationReduction := by
  intro p _ _ W n ζ ξ κ Z X L hF _ hU hL z t y a
  have hUAtZ := nondegenerate_pair_of_nondegenerate_zero hU z
  have pull : ∀ s, ξ (shearedPair Z X z) (pairRow s) a =
      ξ (shearedPair Z X 0) (pairRow ((z.val : ResidueClosureWittVectors p) + s)) a := by
    intro s
    have e := hF.pull (shearedPair Z X 0) (pairShearMatrix (z.val : ℤ)) (pairRow s) a hU
      (by rw [shearedPair_eq_matrix_transform Z X z] at hUAtZ; exact hUAtZ) (is_frame_pair_row3 s)
    rw [← shearedPair_eq_matrix_transform, residueBasisMatrix_mul_pairShear] at e
    simpa using e
  have hframe : IsFrame2 (scaleWittColumn false t (pairRow (y - (z.val : ResidueClosureWittVectors p)))) :=
    is_frame_of_coeff_zero_pivots (by simp [scaleWittColumn, pairRow])
  have e1 : ξ (shearedPair Z X 0) (pairRow y) a =
      ξ (shearedPair Z X z) (pairRow (y - (z.val : ResidueClosureWittVectors p))) a := by
    rw [pull, add_sub_cancel]
  have e2 : ξ (shearedPair Z X 0) (pairRow ((z.val : ResidueClosureWittVectors p) + WittVector.teichmuller p
      ((t⁻¹ : (PrimeFieldClosure p)ˣ) : PrimeFieldClosure p) *
      (y - (z.val : ResidueClosureWittVectors p)))) a = ξ (shearedPair Z X z)
          (scaleWittColumn false t (pairRow (y - (z.val : ResidueClosureWittVectors p)))) a := by
    rw [← pull, ← hF.unit (shearedPair Z X z) _ a
        (fun _ => WittVector.teichmuller p ((t⁻¹ : (PrimeFieldClosure p)ˣ) : PrimeFieldClosure p)) hUAtZ hframe
      fun _ => (Units.isUnit _).map (WittVector.teichmuller p)]
    congr 1
    ext α β
    cases β
    · simp [scaleWittColumn, pairRow, ← mul_assoc, ← map_mul]
    · simp [scaleWittColumn, pairRow]
  have h := (hL z).2 _ a t (is_frame_pair_row3 (y - (z.val : ResidueClosureWittVectors p)))
  beta_reduce at h ⊢
  rw [← e1, ← e2] at h
  exact h

end ArithmeticCore.NumberFields.AuxiliaryEstimates

end

end

section

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields.AuxiliaryEstimates
open AuxiliaryTheory AuxiliaryTheory.EffectiveMixedShimuraModelForm MetricCone AuxiliaryTheory.CoordinateModels ArithmeticCore.NumberFields
open AuxiliaryTheory.PrimeCoordinates (PrimeFieldClosure ResidueClosureModel)

namespace TorusPairApproximationOfShears

theorem geometric_approx_smul_trans {p : ℕ} {L : Type} [CompleteValuedLattice L] {e f : ℕ → ValPreservingAut L} {x : ℕ → Filtration2 L}
    {y z : Filtration2 L}
    (h : HasGeometricApproximation p (fun D => e D • x D) y) (h' : HasGeometricApproximation p (fun D => f D • y) z) :
    HasGeometricApproximation p (fun D => f D • e D • x D) z := by
  obtain ⟨c, hc⟩ := h
  obtain ⟨c', hc'⟩ := h'
  refine ⟨c + c', ?_⟩
  filter_upwards [hc, hc'] with D hD hD'
  exact add_div c c' _ ▸ (hD.smul (f D)).trans hD'

variable {p : ℕ} [Fact p.Prime]

theorem teichmuller_neg_one_of_ne_two2 (hp : p ≠ 2) : WittVector.teichmuller p (-1 : PrimeFieldClosure p) = -1 := by
  have sq : WittVector.teichmuller p (-1 : PrimeFieldClosure p) * WittVector.teichmuller p (-1 : PrimeFieldClosure p) = 1 := by
    rw [← map_mul, neg_one_mul, neg_neg, map_one]
  refine (mul_self_eq_one_iff.1 sq).resolve_left fun h => ?_
  have h0 := congrArg (fun x : ResidueClosureWittVectors p => x.coeff 0) h
  simp only [WittVector.teichmuller_coeff_zero, WittVector.one_coeff_zero] at h0
  have two : ((2 : ℕ) : PrimeFieldClosure p) = 0 := by push_cast; linear_combination -h0
  have dvd : p ∣ 2 := (CharP.cast_eq_zero_iff (PrimeFieldClosure p) p 2).1 two
  exact hp ((Nat.prime_dvd_prime_iff_eq Fact.out Nat.prime_two).1 dvd)

theorem quadraticRootUnit_neg_one (D : ℕ) : inverseFrobeniusUnit D (-1 : (PrimeFieldClosure p)ˣ) = -1 :=
  Units.ext (by simp [inverseFrobeniusUnit])

variable {W : ResidueClosureModel p} {n : ℕ}

theorem torusPair_eq_signed_shears (L : ZMod (p ^ n) → GradingRep W.M) (D : ℕ) (w : ZMod (p ^ n)) (u : (PrimeFieldClosure p)ˣ) :
    unitAction2 (conjugatedTorusPair L D w (inverseIterateFrobenius D (u : PrimeFieldClosure p))) =
      unitAction2 ((L 0).tor p D (inverseFrobeniusUnit D u⁻¹)) * unitAction2 ((L (w * 2⁻¹)).tor p D (inverseFrobeniusUnit D (-1))) *
        unitAction2 ((L 0).tor p D (inverseFrobeniusUnit D (-1))) * unitAction2 ((L 0).tor p D (inverseFrobeniusUnit D u)) := by
  have h : inverseIterateFrobenius D (u : PrimeFieldClosure p) ≠ 0 := (inverseFrobeniusUnit D u).ne_zero
  have hu : Units.mk0 (inverseIterateFrobenius D (u : PrimeFieldClosure p)) h = inverseFrobeniusUnit D u := Units.ext rfl
  have hi : inverseFrobeniusUnit D u⁻¹ = (inverseFrobeniusUnit D u)⁻¹ := map_inv (Units.map _) u
  unfold conjugatedTorusPair
  simp only [h, ↓reduceDIte]
  rw [hu, torusReflectionPair, hi, quadraticRootUnit_neg_one]
  simp only [map_mul, map_inv, mul_assoc]

end TorusPairApproximationOfShears

open TorusPairApproximationOfShears in
theorem torus_pair_approximation_of_shears : TorusPairApproximationOfShears := by
  intro p _ _ W n ζ ξ V L hp hL2 hU hT w t y a
  by_cases ht : t = 0
  · subst ht
    refine ⟨0, .of_forall fun D => ?_⟩
    have root : inverseIterateFrobenius D (0 : PrimeFieldClosure p) = 0 := map_zero _
    beta_reduce
    simp only [root, conjugatedTorusPair_zero, map_one, one_smul, zero_div, WittVector.teichmuller_zero, zero_mul,
        add_zero]
    exact ControlledApprox.refl2 _ le_rfl
  · set u := Units.mk0 t ht
    have step := geometric_approx_smul_trans (geometric_approx_smul_trans
        (geometric_approx_smul_trans (hT 0 u y a) (hT 0 (-1) _ a))
      (hT (w * 2⁻¹) (-1) _ a)) (hT 0 u⁻¹ _ a)
    convert step using 1
    · funext D
      rw [show t = (u : PrimeFieldClosure p) from rfl, torusPair_eq_signed_shears, mul_smul, mul_smul, mul_smul]
    · have hframe : IsFrame2 (pairRow (y + WittVector.teichmuller p t * (w.val : ResidueClosureWittVectors p))) := by
        refine linearIndependent_unique_iff.2 fun h => ?_
        have h1 := congrFun h false
        simp [pairRow] at h1
      refine hL2.congr V _ _ a hU hframe fun _ l => ?_
      cases l
      · simp [pairRow]
      · simp only [pairRow, Matrix.of_apply, ite_true, ZMod.val_zero, Nat.cast_zero, sub_zero,
            zero_add, inv_inv,
          Units.val_inv_eq_inv_val, Units.val_neg, Units.val_one, inv_neg, inv_one,
              teichmuller_neg_one_of_ne_two2 hp]
        rw [show (u : PrimeFieldClosure p) = t from rfl]
        have hTeichMulInv : WittVector.teichmuller p t * WittVector.teichmuller p t⁻¹ = 1 := by
          rw [← map_mul, mul_inv_cancel₀ ht, map_one]
        have hw : (p : ResidueClosureWittVectors p) ^ n ∣ (w.val : ResidueClosureWittVectors p) - 2 * ((w * 2⁻¹).val : ResidueClosureWittVectors p) := by
          have hcop : Nat.Coprime 2 (p ^ n) :=
            ((Nat.coprime_primes Nat.prime_two Fact.out).2 (Ne.symm hp)).pow_right n
          have h2 : (2 : ZMod (p ^ n)) * 2⁻¹ = 1 := by exact_mod_cast ZMod.coe_mul_inv_eq_one 2 hcop
          have hz : (((w.val : ℤ) - 2 * ((w * 2⁻¹).val : ℤ) : ℤ) : ZMod (p ^ n)) = 0 := by
            push_cast
            simp only [ZMod.natCast_val, ZMod.cast_id', id]
            rw [mul_left_comm, h2, mul_one, sub_self]
          have hd := map_dvd (Int.castRingHom (ResidueClosureWittVectors p))
              ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 hz)
          rw [Int.coe_castRingHom] at hd
          push_cast at hd
          exact hd
        convert hw.mul_left (WittVector.teichmuller p t) using 1
        linear_combination (-y) * hTeichMulInv

end ArithmeticCore.NumberFields.AuxiliaryEstimates

end

end
