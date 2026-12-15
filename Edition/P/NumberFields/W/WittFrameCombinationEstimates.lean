/- Reading edition
Defines combinations indexed by Witt frames and specifies continuity, row interpolation,
transport, torus approximation, and distance bounds for comparison with prime-power
combinations.
-/

import P.CoordinateModels.T.TransportOfWittActionApproximations
import P.CoordinateModels.W.WittVectorTorusProducts
import P.CoordinateModels.S.SeparatedIntervalFrameApproximation
import P.NumberFields.W.WittVanishingAndRuleInequalities

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields
open AuxiliaryTheory AuxiliaryTheory.EffectiveMixedShimuraModelForm MetricCone
open AuxiliaryTheory.CoordinateModels (MatchedGenerated BlockData ControlledApprox unitAction2)

variable {p : ℕ} [Fact p.Prime] [NeZero p]

def WittFrameCombination (W : PrimeCoordinates.ResidueClosureModel p) (n : ℕ) : Type 1 :=
  ∀ {A σ : Type} [Fintype A] [Fintype σ], (A → SampleDomain → ZMod (p ^ n)) → Matrix σ A (ResidueClosureWittVectors p) →
      (σ × Fin n → ℝ≥0) → W.M.F

def IsFrame2 {A σ : Type} (w : Matrix σ A (ResidueClosureWittVectors p)) : Prop :=
  LinearIndependent (PrimeCoordinates.PrimeFieldClosure p) fun α l => (w α l).coeff 0

def inverseBasisMatrix {A σ B : Type} [Fintype B] [DecidableEq σ] (top bot : B → σ) (s : ResidueClosureWittVectors p)
    (w : Matrix σ A (ResidueClosureWittVectors p)) :
    Matrix σ A (ResidueClosureWittVectors p) := fun α l => w α l + ∑ β, if top β = α then s * w (bot β) l else 0

def adjacentLevelWeights {n : ℕ} (j : Fin n) : Bool × Fin n → ℝ≥0 := fun x =>
  if x.1 then (if (x.2 : ℕ) + 1 = j then 1 else 0) else if x.2 = j then 1 else 0

def wittResiduePoint (s : ResidueClosureWittVectors p) : OnePoint (PrimeCoordinates.PrimeFieldClosure p) := (s.coeff 0 : PrimeCoordinates.PrimeFieldClosure p)

variable {W : PrimeCoordinates.ResidueClosureModel p} {n : ℕ}

structure WittFrameCombinationLaws (ζ : PrimePowerCombination W n) (ξ : WittFrameCombination W n) (κ : ℝ) : Prop where
  base : ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (E : σ → SampleDomain → ZMod (p ^ n)) a,
      Uniform2 (fun ω α => E α ω) →
    ξ E 1 a = ζ E a
  pull : ∀ {A A' σ : Type} [Fintype A] [DecidableEq A] [Fintype A'] [DecidableEq A'] [Fintype σ]
    (Z : A' → SampleDomain → ZMod (p ^ n)) (L : Matrix A A' ℤ) (w : Matrix σ A (ResidueClosureWittVectors p)) a,
        Uniform2 (fun ω α => Z α ω) →
    Uniform2 (fun ω α => ∑ β, (L α β : ZMod (p ^ n)) * Z β ω) → IsFrame2 w →
    ξ (fun α ω => ∑ β, (L α β : ZMod (p ^ n)) * Z β ω) w a =
        ξ Z (w * L.map (Int.cast : ℤ → ResidueClosureWittVectors p)) a
  hEquivariant : ∀ {A σ : Type} [Fintype A] [DecidableEq A] [Fintype σ] (Z : A → SampleDomain → ZMod (p ^ n))
      (w : Matrix σ A (ResidueClosureWittVectors p)) a
    (g : finiteRenamingGroup), Uniform2 (fun ω α => Z α ω) → IsFrame2 w → g • ξ Z w a = ξ (fun α => rename2 g (Z α)) w a
  add : ∀ {A σ : Type} [Fintype A] [DecidableEq A] [Fintype σ] (Z : A → SampleDomain → ZMod (p ^ n))
      (w : Matrix σ A (ResidueClosureWittVectors p)) a b,
    Uniform2 (fun ω α => Z α ω) → IsFrame2 w → ξ Z w (a + b) = ξ Z w a ⊞₂ ξ Z w b
  smul : ∀ {A σ : Type} [Fintype A] [DecidableEq A] [Fintype σ] (Z : A → SampleDomain → ZMod (p ^ n))
      (w : Matrix σ A (ResidueClosureWittVectors p))
    (t : ℝ≥0) a, Uniform2 (fun ω α => Z α ω) → IsFrame2 w → ξ Z w (t • a) = t • ξ Z w a
  gram : ∀ {A σ : Type} [Fintype A] [DecidableEq A] [Fintype σ] [DecidableEq σ]
      (Z : A → SampleDomain → ZMod (p ^ n))
    (w : Matrix σ A (ResidueClosureWittVectors p)) a b, Uniform2 (fun ω α => Z α ω) → IsFrame2 w →
    pairing2 (ξ Z w a) (ξ Z w b) = ∑ x, ∑ y, (a x : ℝ) * EffectiveMixedShimuraModelForm.blockMinGram σ n κ x y * b y
  sub : ∀ {A σ τ : Type} [Fintype A] [DecidableEq A] [Fintype σ] [Fintype τ]
      (Z : A → SampleDomain → ZMod (p ^ n))
    (w : Matrix σ A (ResidueClosureWittVectors p)) (i : τ ↪ σ) a, Uniform2 (fun ω α => Z α ω) → IsFrame2 w →
        (∀ q, q.1 ∉ Set.range i → a q = 0) →
    ξ Z w a = ξ Z (w.submatrix i id) fun q => a (i q.1, q.2)
  normal : ∀ {A σ : Type} [Fintype A] [DecidableEq A] [Fintype σ] (Z : A → SampleDomain → ZMod (p ^ n))
      (w : Matrix σ A (ResidueClosureWittVectors p)) a,
    Uniform2 (fun ω α => Z α ω) → IsFrame2 w → MatchedGenerated (ξ Z w a)
  unit : ∀ {A σ : Type} [Fintype A] [DecidableEq A] [Fintype σ] (Z : A → SampleDomain → ZMod (p ^ n))
      (w : Matrix σ A (ResidueClosureWittVectors p)) a
    (u : σ → ResidueClosureWittVectors p), Uniform2 (fun ω α => Z α ω) → IsFrame2 w → (∀ α, IsUnit (u α)) →
    ξ Z (Matrix.of fun α l => u α * w α l) a = ξ Z w a
  shearMatrix : ∀ {A σ : Type} [Fintype A] [DecidableEq A] [Fintype σ] [DecidableEq σ]
      (Z : A → SampleDomain → ZMod (p ^ n))
    (w : Matrix σ A (ResidueClosureWittVectors p)) a (α γ : σ) (i : ℕ) (χ : ResidueClosureWittVectors p), α ≠ γ → Uniform2 (fun ω α => Z α ω) →
        IsFrame2 w →
    (∀ m, level2 (fun j => a (α, j)) (m + i) ≤ level2 (fun j => a (γ, j)) m) →
    ξ Z (w.updateRow α (w α + ((p : ResidueClosureWittVectors p) ^ i * χ) • w γ)) a = ξ Z w a

def frameContinuityBound (ξ : WittFrameCombination W n) (l : ℝ≥0) : Prop :=
  ∀ {A σ : Type} [Fintype A] [DecidableEq A] [Fintype σ] (Z Z' : A → SampleDomain → ZMod (p ^ n))
      (w : Matrix σ A (ResidueClosureWittVectors p)) a,
    Uniform2 (fun ω α => Z α ω) → Uniform2 (fun ω α => Z' α ω) → IsFrame2 w →
    dist (ξ Z w a) (ξ Z' w a) ≤ 4 * (l * n * ∑ x, (a x : ℝ)) * ∑ α,
        √(PrimeCoordinates.H fun ω => Z α ω - Z' α ω)

def rowInterpolationGramBound (ξ : WittFrameCombination W n) (κ : ℝ) : Prop :=
  ∀ {A σ B : Type} [Fintype A] [DecidableEq A] [Fintype σ] [DecidableEq σ] [Fintype B]
    (Z : A → SampleDomain → ZMod (p ^ n)) (w : Matrix σ A (ResidueClosureWittVectors p)) a (top bot : B → σ) (k : ℕ)
    (N : Fin k → ℤ)
    (u : Fin k → W.M.F) (s : ResidueClosureWittVectors p), Uniform2 (fun ω α => Z α ω) → IsFrame2 w →
        Function.Injective (Sum.elim top bot) →
    (∀ β, InterlacingTails (fun j => a (top β, j)) fun j => a (bot β, j)) →
        Function.Injective (fun v => (N v : ZMod p)) →
    (∀ v, IsUnit (s - (N v : ResidueClosureWittVectors p))) →
    ∑ v, norm2 (ξ Z w a) * (norm2 (ξ Z w a) - dist (u v) (ξ Z (inverseBasisMatrix top bot (N v : ResidueClosureWittVectors p) w) a)) -
        ∑ β, (mass2 n κ (fun j => a (top β, j)) - mass2 n κ fun j => a (bot β, j)) ≤
      pairing2 (perfectFieldFiltration p (fun v => residueProjectivePoint (N v : ZMod p)) u (wittResiduePoint s)) (ξ Z (inverseBasisMatrix top bot s w) a)

def twoRowInterpolationBound (ξ : WittFrameCombination W n) (κ : ℝ) : Prop :=
  ∀ {A : Type} [Fintype A] [DecidableEq A] (Z : A → SampleDomain → ZMod (p ^ n)) (w : Matrix Bool A (ResidueClosureWittVectors p))
      (j : Fin n)
    (k : ℕ) (N : Fin (k + 2) → ℤ) (c : Fin (k + 2) → ℝ≥0) (s : ResidueClosureWittVectors p), Uniform2 (fun ω α => Z α ω) →
        IsFrame2 w →
    Function.Injective (fun v => (N v : ZMod p)) → (∀ v, IsUnit (s - (N v : ResidueClosureWittVectors p))) → c 0 = 1 →
        c 1 = 1 → (∀ v, c v ≤ 1) →
    dist (perfectFieldFiltration p (fun v => residueProjectivePoint (N v : ZMod p))
        (fun v => c v • ξ Z (inverseBasisMatrix (fun _ : Unit => false) (fun _ => true) (N v : ResidueClosureWittVectors p) w)
            (adjacentLevelWeights j))
        (wittResiduePoint s))
      ((∑ v, c v) • ξ Z (inverseBasisMatrix (fun _ : Unit => false) (fun _ => true) s w) (adjacentLevelWeights j)) ≤
          √(2 * κ)

def frameTransport (ξ : WittFrameCombination W n) : Prop :=
  ∀ {A σ I : Type} {τ : I → Type} [Fintype A] [DecidableEq A] [Fintype σ] [DecidableEq σ]
      [∀ i, Fintype (τ i)] [Finite I]
    (Z : A → SampleDomain → ZMod (p ^ n)) (w : Matrix σ A (ResidueClosureWittVectors p)) (L : ∀ i, Matrix (τ i) σ (ResidueClosureWittVectors p))
    (a : ∀ i, τ i × Fin n → ℝ≥0),
    Uniform2 (fun ω α => Z α ω) → IsFrame2 w → (∀ i, IsFrame2 (L i)) →
    ∃ E : σ → SampleDomain → ZMod (p ^ n), Uniform2 (fun ω α => E α ω) ∧ ∀ ε > 0,
      ∃ (Φ Ψ : W.M.toSubmoduleModel.Hom W.M.toSubmoduleModel) (hΦ : FiniteRankModel.PreservesDim Φ) (hΨ : FiniteRankModel.PreservesDim Ψ),
        (∀ y, CoordinateModels.mapFilt hΦ (CoordinateModels.mapFilt hΨ y) = y) ∧
        ∀ i, ControlledApprox (CoordinateModels.mapFilt hΦ (ξ E (L i) (a i))) (ξ Z (L i * w) (a i)) ε

def blockPairRow {σ : Type} [DecidableEq σ] (β : σ) (z : ResidueClosureWittVectors p) : Matrix Unit (σ × Bool) (ResidueClosureWittVectors p) :=
  Matrix.of fun _ x => if x = (β, false) then 1 else if x = (β, true) then z else 0

def blockTorusApproximation (ζ : PrimePowerCombination W n) (ξ : WittFrameCombination W n) (κ : ℝ) : Prop :=
  ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (j : σ → ℕ) (hj : ∀ β, j β < n)
      (E : σ × Bool → SampleDomain → ZMod (p ^ n)),
    Uniform2 (fun ω α => E α ω) → ∃ b : BlockData ζ κ j E, ∀ β (z : ResidueClosureWittVectors p), ∃ c : ℝ, ∀ᶠ D in atTop,
        ∀ x : ResidueClosureWittVectors p,
      (WittVector.frobenius)^[D + j β] x = z →
        ControlledApprox (unitAction2 (CoordinateModels.wittTorusProduct (n := j β + 1) (fun y => ((b.X β).slopeGrading y).map (b.size2 β)) D x) •
            (((b.X β).slopeGrading 0).map (b.size2 β)).up)
          (ξ E (blockPairRow β z) (Pi.single ((), ⟨j β, hj β⟩) 1)) (c / (p : ℝ) ^ D)

structure AuxiliaryEstimates (ζ : PrimePowerCombination W n) (ξ : WittFrameCombination W n) (κ : ℝ) (l : ℝ≥0) : Prop where
  exact : CoordinateModels.IsAdmissibleZeta ζ κ
  spanningFamily : WittFrameCombinationLaws ζ ξ κ
  mod : frameContinuityBound ξ l
  saturated_of_lift_base : rowInterpolationGramBound ξ κ
  fibre : twoRowInterpolationBound ξ κ
  transport : frameTransport ξ
  action : blockTorusApproximation ζ ξ κ

def primePowerApproximationStatement {η : ℝ} {Λ : Finset ℝ} (𝒥 : PrimeCoordinates.CombinationSystem W n η Λ) : Prop :=
  Λ.Nonempty → (∀ l ∈ Λ, PrimeCoordinates.joinShiftedUnit η l ⊆ CoordinateModels.admissibleWindow p) → ∀ lam : ℝ≥0,
      (∀ l ∈ Λ, PrimeCoordinates.upperWindow η l ≤ lam) →
    ∃ (ζ : PrimePowerCombination W n) (ξ : WittFrameCombination W n), PrimePowerCombinationLaws ζ (CoordinateModels.intervalFirstMomentSum η Λ) (CoordinateModels.intervalLengthSum η Λ) lam ∧
      AuxiliaryEstimates ζ ξ (CoordinateModels.intervalFirstMomentSum η Λ) lam ∧
      ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (E : σ → SampleDomain → ZMod (p ^ n)) (a : σ × Fin n → ℝ≥0),
        Uniform2 (fun ω α => E α ω) →
        dist (ζ E a) (schemeTensor 𝒥 E a) ^ 2 ≤ n * (∑ q, (a q : ℝ)) ^ 2 *
            ((η * lam) ^ 2 * (Λ.card * PrimeCoordinates.dyadicScale η))

end ArithmeticCore.NumberFields
