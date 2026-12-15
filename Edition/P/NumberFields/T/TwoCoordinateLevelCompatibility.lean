/- Reading edition
Combines integer row compatibility, compatible opposite filtrations and torus
approximation estimates to establish level compatibility for two-coordinate Teichmüller
rows.
-/

import P.NumberFields.W.WittFrameAuxiliaryEstimateAssembly
import P.NumberFields.C.ColumnTorusCompatibilityUnderRenaming
import P.NumberFields.W.WittFrameCompletionAndFiltrationLimits

section

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields.AuxiliaryEstimates
open AuxiliaryTheory AuxiliaryTheory.EffectiveMixedShimuraModelForm MetricCone AuxiliaryTheory.CoordinateModels ArithmeticCore.NumberFields
open AuxiliaryTheory.PrimeCoordinates (PrimeFieldClosure LevelVector LinearGroup basisVector ResidueClosureModel WeightedSupportSystem Core)

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResidueClosureModel p} {n : ℕ}

def pairRow (y : ResidueClosureWittVectors p) : Matrix Unit Bool (ResidueClosureWittVectors p) := Matrix.of fun _ b => if b then y else 1

def shearedPair (Z X : SampleDomain → ZMod (p ^ n)) (z : ZMod (p ^ n)) : Bool → SampleDomain → ZMod (p ^ n) :=
  fun b ω => if b then X ω else Z ω + z * X ω

def AffineTorusApproximation (ξ : WittFrameCombination W n) (V : Bool → SampleDomain → ZMod (p ^ n))
    (L : ZMod (p ^ n) → GradingRep W.M) : Prop :=
  ∀ (z : ZMod (p ^ n)) (t : (PrimeFieldClosure p)ˣ) (y : ResidueClosureWittVectors p) (a : Unit × Fin n → ℝ≥0),
    HasGeometricApproximation p (fun D => unitAction2 ((L z).tor p D (inverseFrobeniusUnit D t)) • ξ V (pairRow y) a)
      (ξ V (pairRow ((z.val : ResidueClosureWittVectors p) + WittVector.teichmuller p ((t⁻¹ : (PrimeFieldClosure p)ˣ) : PrimeFieldClosure p) *
          (y - (z.val : ResidueClosureWittVectors p)))) a)

def TorusTranslationApproximation (ξ : WittFrameCombination W n) (V : Bool → SampleDomain → ZMod (p ^ n))
    (L : ZMod (p ^ n) → GradingRep W.M) : Prop :=
  ∀ (w : ZMod (p ^ n)) (t : PrimeFieldClosure p) (y : ResidueClosureWittVectors p) (a : Unit × Fin n → ℝ≥0),
    HasGeometricApproximation p (fun D => unitAction2 (conjugatedTorusPair L D w (inverseIterateFrobenius D t)) • ξ V (pairRow y) a)
      (ξ V (pairRow (y + WittVector.teichmuller p t * (w.val : ResidueClosureWittVectors p))) a)

def WittProductLineApproximation {D : WeightedSupportSystem W} (S : Scheme2 D) (U : Set ℝ) (lam : ℝ≥0) : Prop :=
  ∀ (o : ℕ) (ξ : WittFrameCombination W (o + 1)) (ι : ℕ ↪ ℕ) (Ω : FiniteRankModel.{0} (PrimeFieldClosure p))
      (X : TorusOrbits o Ω (logInner p (indicatorWeight U) (indicatorWeight U)))
    (φ : Ω.toSubmoduleModel.Hom W.M.toSubmoduleModel) (hφ : FiniteRankModel.PreservesDim φ), IsAdmissibleFrameCombination S U lam o ξ →
    (∀ N, isTame N → FiniteRankModel.mapFiltration φ (hφ Unit) (X.ζ N) = S.extendedRep (indicatorWeight U) lam ι N) → ∀ z : ResidueClosureWittVectors p, ∃ c : ℝ,
        ∀ᶠ D in atTop,
      ∀ x : ResidueClosureWittVectors p, (WittVector.frobenius)^[D + o] x = z →
        ControlledApprox (unitAction2 (wittTorusProduct (fun y => (X.slopeGrading y).map hφ) D x) • ((X.slopeGrading 0).map hφ).up)
          (ξ (shearedPair (coordForm ι (basisVector 0 : LevelVector p o)) (coordForm ι (basisVector 1 : LevelVector p o)) 0) (pairRow z)
              (Pi.single ((), Fin.last o) 1))
          (c / (p : ℝ) ^ D)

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

def IntegralRowLevelCompatibility : Prop := ForAllAdmissibleSchemes fun {p} _ _ {W} _ S U lam m =>
  ∀ (o : ℕ) (ho : o < m + 1) (ξ : WittFrameCombination W (m + 1)) (compositeMap : WittFrameCombination W (o + 1)),
      IsAdmissibleFrameCombination S U lam m ξ →
    IsAdmissibleFrameCombination S U lam o compositeMap → ∀ {A : Type} [Fintype A] [DecidableEq A]
        (Z : A → SampleDomain → ZMod (p ^ (m + 1)))
      (w : Matrix Unit A (ResidueClosureWittVectors p)), Uniform2 (fun ω α => Z α ω) → IsFrame2 w →
      (∀ k, ∃ r : ℤ, (p : ResidueClosureWittVectors p) ^ (o + 1) ∣ w () k - r) →
      compositeMap (fun α ω => PrimeCoordinates.reduce2 p (o + 1) (Z α ω)) w (Pi.single ((), Fin.last o) 1) =
        ξ Z w (Pi.single ((), ⟨o, ho⟩) 1)

def CrossLevelTorusApproximation : Prop := ForAllAdmissibleSchemes fun {p} _ _ {W} _ S U lam m =>
  ∀ (o : ℕ), o < m + 1 → ∀ (ι : ℕ ↪ ℕ) (c : ℕ) (t : (PrimeFieldClosure p)ˣ) (family10 : SampleDomain → ZMod (p ^ (m + 1)))
      (N N' : GradingRep W.M), c ≤ o →
    (fun ω => PrimeCoordinates.reduce2 p (o + 1) (family10 ω)) = coordForm ι (basisVector 0 : LevelVector p o) →
    Uniform2 (fun ω b => shearedPair family10 (coordForm ι (basisVector 1 : LevelVector p m)) 0 b ω) →
    N.up = S.extendedRep (indicatorWeight U) lam ι (toFamily2 (basisVector 1 : LevelVector p m)) → N.down2 =
        S.extendedRep (indicatorWeight U) lam ι (hyp (1 : LinearGroup p m) 1) →
    N'.up = S.extendedRep (indicatorWeight U) lam ι (toFamily2 (basisVector 0 : LevelVector p o)) → N'.down2 =
        S.extendedRep (indicatorWeight U) lam ι (hyp (1 : LinearGroup p o) 0) →
    ∃ C : ℝ, ∀ᶠ D in atTop,
      ControlledApprox (unitAction2 (N'.tor p D (inverseFrobeniusUnit D t⁻¹)) •
          S.G (indicatorWeight U) (o + 1) (o + 1) (fun ω =>
              PrimeCoordinates.reduce2 p (o + 1) (family10 ω + (p : ZMod (p ^ (m + 1))) ^ c *
            coordForm ι (basisVector 1 : LevelVector p m) ω)))
        (unitAction2 (N.tor p D (inverseFrobeniusUnit D t)) •
          S.G (indicatorWeight U) (o + 1) (o + 1) (fun ω =>
              PrimeCoordinates.reduce2 p (o + 1) (family10 ω + (p : ZMod (p ^ (m + 1))) ^ c *
            coordForm ι (basisVector 1 : LevelVector p m) ω)))
        (C / (p : ℝ) ^ D)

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

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResidueClosureModel p} {n : ℕ}

def singleRowMatrix {A : Type} (r : A → ResidueClosureWittVectors p) : Matrix Unit A (ResidueClosureWittVectors p) := Matrix.of fun _ => r

def teichmullerDigitRow {A L : Type} [Fintype L] [DecidableEq A] (k : L → A) (c : L → ℕ) (t : L → PrimeFieldClosure p) : A →
    ResidueClosureWittVectors p :=
  ∑ l, Pi.single (k l) ((p : ResidueClosureWittVectors p) ^ c l * WittVector.teichmuller p (t l))

def auxiliaryRowBoxSum (ξ : WittFrameCombination W n) {A L N : Type} [Fintype A] [Fintype L] [Fintype N] [DecidableEq A]
    [DecidableEq L]
    [DecidableEq N] (Z : A → SampleDomain → ZMod (p ^ n)) (V : N × L → SampleDomain → ZMod (p ^ n)) (k : L → A)
        (c : L → ℕ)
    (t : L → PrimeFieldClosure p) (j : Fin n) (i : N) : W.M.F :=
  ξ (Sum.elim Z V) (singleRowMatrix (Sum.elim 0 fun q => if q.1 = i then 1 else 0))
      (Pi.single ((), j) 1) ⊞₂
    PrimeCoordinates.coneSum Finset.univ fun l => ξ (Sum.elim Z V)
      (singleRowMatrix (Sum.elim (Pi.single (k l) ((p : ResidueClosureWittVectors p) ^ c l * WittVector.teichmuller p (t l)))
          (Pi.single (i, l) 1)))
      (Pi.single ((), j) 1)

def ExpandedFrameAveraging : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : ResidueClosureModel p) (n : ℕ) (ζ : PrimePowerCombination W n) (ξ : WittFrameCombination W n)
      (κ : ℝ),
    WittFrameCombinationLaws ζ ξ κ → ∀ {A : Type} [Fintype A] [DecidableEq A] (Z : A → SampleDomain → ZMod (p ^ n))
        (N L : ℕ)
      (V : Fin (N + 1) × Fin L → SampleDomain → ZMod (p ^ n)) (k : Fin L → A) (c : Fin L → ℕ)
      (t : Fin L → PrimeFieldClosure p) (j : Fin n),
      Uniform2 (fun ω α => Sum.elim Z V α ω) → IsFrame2 (singleRowMatrix (teichmullerDigitRow k c t)) →
      dist (ξ Z (singleRowMatrix (teichmullerDigitRow k c t)) (Pi.single ((), j) 1))
          (PrimeCoordinates.coneSum Finset.univ fun i =>
              ((N + 1 : ℕ) : ℝ≥0)⁻¹ • auxiliaryRowBoxSum ξ Z V k c t j i) ^ 2 ≤
        L * ((j : ℝ) + 1) * κ / (N + 1)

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

def CrossLevelColumnGradings : Prop := ForAllAdmissibleSchemes fun {p} _ _ {W} _ S U lam m =>
  ∀ (o : ℕ), o < m + 1 → ∀ (ξ : WittFrameCombination W (m + 1)) (compositeMap : WittFrameCombination W (o + 1)) (ι : ℕ ↪ ℕ)
    (family10 : SampleDomain → ZMod (p ^ (m + 1))), IsAdmissibleFrameCombination S U lam m ξ → IsAdmissibleFrameCombination S U lam o compositeMap →
    (fun ω => PrimeCoordinates.reduce2 p (o + 1) (family10 ω)) = coordForm ι (basisVector 0 : LevelVector p o) →
    (∃ I : Finset CoordSlot, pairIndex p m ι 1 ∉ I ∧ DependsOn family10 (I : Set CoordSlot)) →
    Uniform2 (fun ω b => shearedPair family10 (coordForm ι (basisVector 1 : LevelVector p m)) 0 b ω) →
    (∃ N : GradingRep W.M, ColumnTorusCompatibility (S.trivial_of_quartic_vanish (indicatorWeight U) (m + 1)) ξ
        (shearedPair family10 (coordForm ι (basisVector 1 : LevelVector p m)) 0) true N ∧
      N.up = S.extendedRep (indicatorWeight U) lam ι (toFamily2 (basisVector 1 : LevelVector p m)) ∧ N.down2 =
          S.extendedRep (indicatorWeight U) lam ι (hyp (1 : LinearGroup p m) 1)) ∧
    ∃ N' : GradingRep W.M, ColumnTorusCompatibility (S.trivial_of_quartic_vanish (indicatorWeight U) (o + 1)) compositeMap
        (fun b ω => PrimeCoordinates.reduce2 p (o + 1) (shearedPair family10 (coordForm ι (basisVector 1 : LevelVector p m)) 0 b ω)) false N' ∧
      N'.up = S.extendedRep (indicatorWeight U) lam ι (toFamily2 (basisVector 0 : LevelVector p o)) ∧ N'.down2 =
          S.extendedRep (indicatorWeight U) lam ι (hyp (1 : LinearGroup p o) 0)

def CrossLevelGradingReduction : Prop := ColumnTorusRenaming → CoordinateFiltrationRenaming → CrossLevelColumnGradings

def StandardPairLevelCompatibility : Prop := ForAllAdmissibleSchemes fun {p} _ _ {W} _ S U lam m =>
  ∀ (o : ℕ) (ho : o < m + 1) (ξ : WittFrameCombination W (m + 1)) (compositeMap : WittFrameCombination W (o + 1)) (ι : ℕ ↪ ℕ)
    (family10 : SampleDomain → ZMod (p ^ (m + 1))) (c : ℕ) (t : PrimeFieldClosure p), IsAdmissibleFrameCombination S U lam m ξ →
             IsAdmissibleFrameCombination S U lam o compositeMap →
    (fun ω => PrimeCoordinates.reduce2 p (o + 1) (family10 ω)) = coordForm ι (basisVector 0 : LevelVector p o) →
    (∃ I : Finset CoordSlot, pairIndex p m ι 1 ∉ I ∧ DependsOn family10 (I : Set CoordSlot)) →
    Uniform2 (fun ω b => shearedPair family10 (coordForm ι (basisVector 1 : LevelVector p m)) 0 b ω) →
    compositeMap (fun b ω => PrimeCoordinates.reduce2 p (o + 1) (shearedPair family10 (coordForm ι (basisVector 1 : LevelVector p m)) 0 b ω))
             (pairRow ((p : ResidueClosureWittVectors p) ^ c * WittVector.teichmuller p t)) (Pi.single ((), Fin.last o) 1) =
      ξ (shearedPair family10 (coordForm ι (basisVector 1 : LevelVector p m)) 0)
          (pairRow ((p : ResidueClosureWittVectors p) ^ c * WittVector.teichmuller p t))
        (Pi.single ((), ⟨o, ho⟩) 1)

def StandardPairCompatibilityReduction : Prop := FiltrationApproximationLaws → IntegralRowLevelCompatibility → CrossLevelColumnGradings → CrossLevelTorusApproximation →
    StandardPairLevelCompatibility

def TwoCoordinateRowReduction : Prop := StandardPairLevelCompatibility → ForAllAdmissibleSchemes fun S U lam m =>
    RowLevelCompatibility S U lam m IsTwoCoordinateTeichmullerRow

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

def CrossLevelOppositeCompatibility : Prop := ForAllAdmissibleSchemes fun {p} _ _ {W} _ S U lam m =>
  ∀ (o : ℕ), o < m + 1 → ∀ (ι : ℕ ↪ ℕ) (N N' : GradingRep W.M),
    N.up = S.extendedRep (indicatorWeight U) lam ι (toFamily2 (basisVector 1 : LevelVector p m)) → N.down2 =
        S.extendedRep (indicatorWeight U) lam ι (hyp (1 : LinearGroup p m) 1) →
    N'.up = S.extendedRep (indicatorWeight U) lam ι (toFamily2 (basisVector 0 : LevelVector p o)) → N'.down2 =
        S.extendedRep (indicatorWeight U) lam ι (hyp (1 : LinearGroup p o) 0) →
    Filtration2.CompatibleOppositePairs (fun b : Bool => if b then N.up else N'.up) (fun b => if b then N.down2 else N'.down2)

def CrossLevelSumCancellation : Prop := ForAllAdmissibleSchemes fun {p} _ _ {W} _ S U lam m =>
  ∀ (o : ℕ), o < m + 1 → ∀ (ι : ℕ ↪ ℕ) (c : ℕ) (family10 : SampleDomain → ZMod (p ^ (m + 1)))
      (N N' : GradingRep W.M), c ≤ o →
    (fun ω => PrimeCoordinates.reduce2 p (o + 1) (family10 ω)) = coordForm ι (basisVector 0 : LevelVector p o) →
    Uniform2 (fun ω b => shearedPair family10 (coordForm ι (basisVector 1 : LevelVector p m)) 0 b ω) →
    N.up = S.extendedRep (indicatorWeight U) lam ι (toFamily2 (basisVector 1 : LevelVector p m)) → N.down2 =
        S.extendedRep (indicatorWeight U) lam ι (hyp (1 : LinearGroup p m) 1) →
    N'.up = S.extendedRep (indicatorWeight U) lam ι (toFamily2 (basisVector 0 : LevelVector p o)) → N'.down2 =
        S.extendedRep (indicatorWeight U) lam ι (hyp (1 : LinearGroup p o) 0) →
    Filtration2.CancelsOnSteps (N'.up ⊞₂ N.up) (N'.down2 ⊞₂ N.down2)
      (S.G (indicatorWeight U) (o + 1) (o + 1) (fun ω =>
          PrimeCoordinates.reduce2 p (o + 1) (family10 ω + (p : ZMod (p ^ (m + 1))) ^ c *
        coordForm ι (basisVector 1 : LevelVector p m) ω)))

def LowerGradingFiltrationBound : Prop := ForAllAdmissibleSchemes fun {p} _ _ {W} _ S U lam m =>
  ∀ (o : ℕ), o < m + 1 → ∀ (ι : ℕ ↪ ℕ) (c : ℕ) (family10 : SampleDomain → ZMod (p ^ (m + 1)))
      (N' : GradingRep W.M), c ≤ o →
    (fun ω => PrimeCoordinates.reduce2 p (o + 1) (family10 ω)) = coordForm ι (basisVector 0 : LevelVector p o) →
    Uniform2 (fun ω b => shearedPair family10 (coordForm ι (basisVector 1 : LevelVector p m)) 0 b ω) →
    N'.up = S.extendedRep (indicatorWeight U) lam ι (toFamily2 (basisVector 0 : LevelVector p o)) → N'.down2 =
        S.extendedRep (indicatorWeight U) lam ι (hyp (1 : LinearGroup p o) 0) →
    ∃ c' : ℝ, ∀ᶠ D in atTop, N'.PrimeFiltrationFamily p D c'
      (S.G (indicatorWeight U) (o + 1) (o + 1) (fun ω =>
          PrimeCoordinates.reduce2 p (o + 1) (family10 ω + (p : ZMod (p ^ (m + 1))) ^ c *
        coordForm ι (basisVector 1 : LevelVector p m) ω)))

end ArithmeticCore.NumberFields.AuxiliaryEstimates

end

end

section

open MeasureTheory Filter
open scoped NNReal
noncomputable section
namespace ArithmeticCore.NumberFields.AuxiliaryEstimates
open AuxiliaryTheory AuxiliaryTheory.EffectiveMixedShimuraModelForm MetricCone AuxiliaryTheory.CoordinateModels ArithmeticCore.NumberFields

namespace CrossLevelTorusEstimates
variable {K : Type} [Field K] {M : FiniteRankModel.{0} K}

theorem inverse_torus_approx_of_cancellation {p D : ℕ} (hp : p ≠ 0) {N₁ N₂ : GradingRep M}
    (hC : Filtration2.CompatibleOppositePairs (fun b : Bool => if b then N₂.up else N₁.up)
        (fun b => if b then N₂.down2 else N₁.down2))
    {y : M.F} (hk : Filtration2.CancelsOnSteps (N₁.up ⊞₂ N₂.up) (N₁.down2 ⊞₂ N₂.down2) y) {c : ℝ} (hF : N₁.PrimeFiltrationFamily p D c y)
    (t : Kˣ) :
    ControlledApprox (unitAction2 (N₁.tor p D t⁻¹) • y) (unitAction2 (N₂.tor p D t) • y) ((c + c) / (p : ℝ) ^ D) := by
  obtain ⟨C, coord, -⟩ := hC.exists_cellDecomposition
  have H₁ : IsL2Measurable C fun q => q false :=
    ⟨measurable_pi_apply _, MeasureFiltrations.memLp_two_of_cell_eq_step C (measurable_pi_apply _) fun a =>
        (coord false a).1⟩
  have H₂ : IsL2Measurable C fun q => q true :=
    ⟨measurable_pi_apply _, MeasureFiltrations.memLp_two_of_cell_eq_step C (measurable_pi_apply _) fun a =>
        (coord true a).1⟩
  have e₁ : ofL2Function H₁ = N₁ := ofL2_eq H₁ (fun a => (coord false a).1) fun a => (coord false a).2
  have e₂ : ofL2Function H₂ = N₂ := ofL2_eq H₂ (fun a => (coord true a).1) fun a => (coord true a).2
  have eL : (H₁.add H₂).mem.toLp (fun q => q false + q true) = H₁.mem.toLp _ + H₂.mem.toLp _ :=
    H₁.mem.toLp_add H₂.mem
  have up : (ofL2Function (H₁.add H₂)).up = N₁.up ⊞₂ N₂.up := by
    rw [← e₁, ← e₂]
    show C.level2 _ = C.level2 _ ⊞₂ C.level2 _
    rw [← C.filtration_add]
    exact congrArg C.level2 eL
  have down2 : (ofL2Function (H₁.add H₂)).down2 = N₁.down2 ⊞₂ N₂.down2 := by
    rw [← e₁, ← e₂]
    show C.level2 _ = C.level2 _ ⊞₂ C.level2 _
    rw [← C.filtration_add, ← neg_add]
    exact congrArg (fun f => C.level2 (-f)) eL
  have eval_pairing_cancels : (ofL2Function (H₁.add H₂)).CancelsOnSteps y := by
    show Filtration2.CancelsOnSteps _ _ y
    rw [up, down2]
    exact hk
  have F₀ : (ofL2Function (H₁.add H₂)).PrimeFiltrationFamily p D 0 y := GradingRep.PrimeFiltrationFamily.of_cancels eval_pairing_cancels
  have F₁ : (ofL2Function H₁).PrimeFiltrationFamily p D c y := e₁ ▸ hF
  have F₂ : (ofL2Function H₂).PrimeFiltrationFamily p D c y := by
    intro f hf hper
    have back : ∀ a, f (a - 1 / (p : ℝ) ^ D) = f a := fun a => by
      rw [← hper (a - 1 / (p : ℝ) ^ D), sub_add_cancel]
    have sh := eigen_comp_pair H₁ (H₁.add H₂) F₁ F₀ (φ := fun q : ℝ × ℝ => f (q.2 - q.1))
      (hf.comp (measurable_snd.sub measurable_fst))
      (fun b a => by simp only; rw [sub_add_eq_sub_sub, back])
      (fun a b => by simp only; rw [add_sub_right_comm, hper])
    rw [add_zero] at sh
    rw [ofL2_calc H₂ hf]
    convert sh using 2
    funext q
    simp
  have fix : unitAction2 ((ofL2Function (H₁.add H₂)).tor p D t) • y = y :=
    smul_eq_self_of_stab fun a => by rw [GradingRep.tor_val]; exact GradingRep.stab_diagonal (eval_pairing_cancels a) _
  have hMulEq := tor_add_approx H₁ H₂ hp F₁ F₂ t
  rw [fix, e₁, e₂, map_mul, mul_smul] at hMulEq
  have := hMulEq.symm.smul (unitAction2 (N₁.tor p D t))⁻¹
  rw [inv_smul_smul, ← map_inv, ← map_inv] at this
  exact this.symm

end CrossLevelTorusEstimates
end ArithmeticCore.NumberFields.AuxiliaryEstimates

end

end

section

open Filter
noncomputable section
namespace ArithmeticCore.NumberFields.AuxiliaryEstimates
open AuxiliaryTheory AuxiliaryTheory.EffectiveMixedShimuraModelForm MetricCone AuxiliaryTheory.CoordinateModels ArithmeticCore.NumberFields

theorem cross_level_torus_approx_of_bounds (comm : CrossLevelOppositeCompatibility) (eval_pairing_cancels : CrossLevelSumCancellation) (agreeOn : LowerGradingFiltrationBound) :
    CrossLevelTorusApproximation := by
  intro p _ _ W _ Dg S U lam m hU hI ok o ho ι c t family10 N N' hc hReductionBound hunif hNSpec hNBound hDivMulLe hNPrimeAux
  obtain ⟨c', hc'⟩ := agreeOn p W Dg S U lam m hU hI ok o ho ι c family10 N' hc hReductionBound hunif hDivMulLe hNPrimeAux
  have hC := comm p W Dg S U lam m hU hI ok o ho ι N N' hNSpec hNBound hDivMulLe hNPrimeAux
  have hk := eval_pairing_cancels p W Dg S U lam m hU hI ok o ho ι c family10 N N' hc hReductionBound hunif hNSpec hNBound hDivMulLe hNPrimeAux
  refine ⟨c' + c', hc'.mono fun D hD => ?_⟩
  have e : inverseFrobeniusUnit D t⁻¹ = (inverseFrobeniusUnit D t)⁻¹ := by simp [inverseFrobeniusUnit]
  rw [e]
  exact CrossLevelTorusEstimates.inverse_torus_approx_of_cancellation (Fact.out : p.Prime).ne_zero hC hk hD (inverseFrobeniusUnit D t)

end ArithmeticCore.NumberFields.AuxiliaryEstimates

end

end

noncomputable section
namespace ArithmeticCore.NumberFields.AuxiliaryEstimates
open ArithmeticCore.NumberFields

theorem two_coordinate_compat_of_estimates (importedIteratedJumpAckermannBound : IntegralRowLevelCompatibility) (levels : CrossLevelGradingReduction)
    (comm : CrossLevelOppositeCompatibility)
    (eval_pairing_cancels : CrossLevelSumCancellation) (agreeOn : LowerGradingFiltrationBound) (hStandardInput : StandardPairCompatibilityReduction)
    (standard : TwoCoordinateRowReduction)
    (move : ColumnTorusRenaming) (coordinate_filtration_renaming : CoordinateFiltrationRenaming) : TwoCoordinateLevelCompatibility :=
  fun lim => standard (hStandardInput lim importedIteratedJumpAckermannBound (levels move coordinate_filtration_renaming) (cross_level_torus_approx_of_bounds comm eval_pairing_cancels agreeOn))

end ArithmeticCore.NumberFields.AuxiliaryEstimates

end
