/- Reading edition
Defines gradings attached to affine lines through opposite hyperplane data, Witt monomial
weights, and structures recording polynomial coefficient bounds for unit families acting
compatibly with base-change point projections.
-/

module

public import P.CoordinateModels.M.MeasurableFunctionalCalculus
public import P.CoordinateModels.Z.ZetaEmbeddingsOfLevelLatticesPart3
import P.CoordinateModels.S.SupportedCoordinateSubmodulesPart2

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.CoordinateModels
open MetricCone AuxiliaryTheory.PrimeCoordinates
variable {K : Type} [Field K] {M : FiniteRankModel.{0} K}

section AffineLineGradings
variable {p m : ℕ} [Fact p.Prime] {Ω : FiniteRankModel.{0} (PrimeFieldClosure p)} {κ : ℝ} (X : TorusOrbits m Ω κ)
theorem TorusOrbits.affine_line_opposite_hyperplane (v : LevelVector p m) :
    Filtration2.IsOpposite (X.ζ (.span _ {basisVector 0 + v.erase 0})) (X.ζ (hyp 1 0)) := by
  have c := SupportedCoordinates.is_compl_span_hyp_of_apply_eq_one (a := 0) (v := basisVector 0 + v.erase 0) (by simp)
  rw [Filtration2.IsOpposite, X.additionLawsExistIff.mod _ _ (.inl (Submodule.fg_span_singleton _))
    (.inr (SupportedCoordinates.hyp_of_cofinite 0)), c.sup_eq_top, c.inf_eq_bot, X.additionLawsExistIff.top, X.additionLawsExistIff.bot,
    box_zero]
def TorusOrbits.affineLineGrading (v : LevelVector p m) : GradingRep Ω := ⟨_, _, X.affine_line_opposite_hyperplane v⟩
def TorusOrbits.slopeGrading (z : ZMod (p ^ (m + 1))) : GradingRep Ω := X.affineLineGrading (z • basisVector 1)
theorem TorusOrbits.slope_grading_up (z : ZMod (p ^ (m + 1))) :
    (X.slopeGrading z).up = X.ζ (linearCombo (basisVector 0 + z • basisVector 1) (m + 1)) := by
  simp [TorusOrbits.slopeGrading, TorusOrbits.affineLineGrading, linearCombo, Finsupp.erase_single_ne]
theorem TorusOrbits.slope_grading_down (z : ZMod (p ^ (m + 1))) : (X.slopeGrading z).down2 = X.ζ (hyp 1 0) := rfl
end AffineLineGradings

variable {p n : ℕ}
def wittMonomial (ξ : WittVector p K) (I : Fin n →₀ ℕ) : K :=
  ∏ j : Fin n, (ξ.coeff j ^ p ^ (n - 1 - j)) ^ I j

structure weightedCoeffBound (N : GradingRep M) (D : ℕ) (f : WittVector p K → Compatibility M) (co : (Fin n →₀ ℕ) → Compatibility M) :
    Prop where
  zero : co 0 = 1
  deg : ∀ I a, N.prob p D a * co I = co I * N.prob p D (a + I.degree)
  up : ∀ ξ a b, b < a → N.prob p D a * f ξ * N.prob p D b = 0
  poly : ∀ ξ a (k : ℕ), N.prob p D a * f ξ * N.prob p D (a + k) =
    ∑ I ∈ Finset.finsuppAntidiag Finset.univ k, wittMonomial ξ I • (co I * N.prob p D (a + k))

structure WittOperatorExpansion [Fact p.Prime] (L : ZMod (p ^ n) → GradingRep M) (D : ℕ) (c : ℝ) where
  U : WittVector p K → (Compatibility M)ˣ
  U_zero : U 0 = 1
  co : (Fin n →₀ ℕ) → Compatibility M
  compat10 : (Fin n →₀ ℕ) → Compatibility M
  blockOfSubmodules : weightedCoeffBound (L 0) D (fun ξ => (U ξ).1) co
  hInvCoeffBound : weightedCoeffBound (L 0) D (fun ξ => (U ξ)⁻¹.1) compat10
  stabilizer_proj_eq_of_cond_indep : ∀ φ, (∀ z, (L z).commutesWithCalc φ) →
    (∀ ξ, Commute φ (U ξ).1) ∧ ∀ I, Commute φ (co I) ∧ Commute φ (compat10 I)
  diagonal_equalizer_stable : ∀ T, (∀ z, (L z).IsCellSplit T) →
    (∀ ξ, Stab (U ξ).1 T ∧ Stab (U ξ)⁻¹.1 T) ∧ ∀ I, Stab (co I) T ∧ Stab (compat10 I) T
  valBound2 : ∀ ξ ε, ControlledApprox (unitAction2 ((U ε)⁻¹ * (U ξ)⁻¹ * U (ξ + ε)) • (L 0).up) (L 0).up (c / (p : ℝ) ^ D)
  pt : ∀ z : ℤ, ControlledApprox (unitAction2 (U z) • (L 0).up) (L z).up (c / (p : ℝ) ^ D)

end AuxiliaryTheory.CoordinateModels
