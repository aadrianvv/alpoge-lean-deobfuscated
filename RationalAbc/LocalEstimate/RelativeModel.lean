import RationalAbc.LocalEstimate.GeometryModel

/-!
# Graded images and the inputs to the relative length bounds

Reading of Alpöge–Anonymous–Claude, project 11. The source passages below
extend the measured model used by GeometryLifts. The projections are
idempotents with finite support and sum one. The field orthogonal
says πᵢ πⱼ = 0 for i ≠ j. A grid space is the image of the selected sum.

A join in a constraint expression corresponds to an intersection of
polynomial conditions. This reversal explains the two operations in
polynomialConstraint. The last two propositions specify the inputs
needed for each relative bound, including the common length estimates.
-/

/- The product law is directional. Orthogonality gives πᵢ πⱼ = 0
for i ≠ j, and exchanging the two indices handles the reverse order.
Together with πᵢ² = πᵢ, it makes the product of sums over two regions
equal to the sum over their intersection.

When the regions are disjoint the two images have zero intersection.
The length of a stable subspace restricted to their union therefore
splits into a sum of two lengths. -/

noncomputable section

namespace RationalAbcReading.LocalGeometry

open LinearSystems.Coordinates.GaussianGrid LinearSystems.Coordinates.WittCoordinates

open LinearSystems.Coordinates (LatticeExpression)

-- Project 11 · P.M18542 · lines 11–20
section
open scoped NNReal ENNReal BigOperators
namespace LinearSystems
universe u

namespace SubmoduleModel
variable {R : Type} [CommRing R] {M : SubmoduleModel.{u} R} {ι κ : Type} [Fintype ι] [Fintype κ]

theorem Sub.mapEnd_mono (f : M.endomorphismAlgebra) {A B : M.Sub ι} (h : A ≤ B) : A.mapEnd f ≤ B.mapEnd f :=
  Submodule.map_mono h
end SubmoduleModel
end LinearSystems
end

-- Project 11 · P.M07586 · lines 7–17
section
open Filter Topology
namespace LinearSystems.Endomorphisms
universe u
open SubmoduleModel SubmoduleModel.Sub ValuedSpace

section Elements
variable {R : Type} [CommRing R] {M : SubmoduleModel.{u} R} {ι : Type} [Fintype ι]

theorem mapEnd_mono (f : M.endomorphismAlgebra) {A B : M.Sub ι} (h : A ≤ B) : A.mapEnd f ≤ B.mapEnd f :=
  (gc_mapEnd_comapEnd f).monotone_l h
end Elements
end LinearSystems.Endomorphisms
end

-- Project 11 · P.M32817 · lines 9–16, 23–24, 29–92
section
open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
namespace LinearSystems.Coordinates.GaussianGrid
open ValuedSpace SubmoduleModel

variable {K : Type} [Field K] {M : ValuedSpace.{0} K}

namespace GridProjections
variable {ι : Type} (G : GridProjections M ι)

open Classical in
private theorem projectGrid_eq_sum (s : Set ι) : G.projectGrid s = ∑ i ∈ G.π.support, if i ∈ s then G.π i else 0 := rfl
open Classical in
private theorem projectGrid_mul_component (s : Set ι) (i : ι) : G.projectGrid s * G.π i = if i ∈ s then G.π i else 0 := by
  rw [projectGrid_eq_sum, Finset.sum_mul, Finset.sum_eq_single i]
  · rw [ite_mul, G.idem, zero_mul]
  · intro j _ hj
    rw [ite_mul, G.orthogonal j i hj, zero_mul, ite_self]
  · intro hi
    simp [Finsupp.notMem_support_iff.1 hi]
theorem projectGrid_singleton (i : ι) : G.projectGrid {i} = G.π i := by
  rw [projectGrid_eq_sum, Finset.sum_eq_single i]
  · simp
  · exact fun j _ hj => by simp [hj]
  · exact fun hi => by simp [Finsupp.notMem_support_iff.1 hi]
theorem projectGrid_mul (s s' : Set ι) : G.projectGrid s * G.projectGrid s' = G.projectGrid (s ∩ s') := by
  rw [G.projectGrid_eq_sum s', projectGrid_eq_sum G (s ∩ s'), Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases h : i ∈ s <;> by_cases h' : i ∈ s' <;> simp [h, h', projectGrid_mul_component]
theorem projectGrid_univ : G.projectGrid Set.univ = 1 := by
  simpa [projectGrid] using G.total
theorem projectGrid_union {s s' : Set ι} (h : Disjoint s s') : G.projectGrid (s ∪ s') = G.projectGrid s + G.projectGrid s' := by
  rw [projectGrid_eq_sum, projectGrid_eq_sum, projectGrid_eq_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hi : i ∈ s
  · simp [hi, Set.disjoint_left.1 h hi]
  · by_cases hi' : i ∈ s' <;> simp [hi, hi']
private theorem projectGrid_apply_twice (s s' : Set ι) (w : M.toSubmoduleModel.W) : (G.projectGrid s).1 ((G.projectGrid s').1 w) = (G.projectGrid (s ∩ s')).1 w :=
  LinearMap.congr_fun (congrArg Subtype.val (G.projectGrid_mul s s')) w
private theorem mem_gridSpace_iff {s : Set ι} {x : Unit → M.toSubmoduleModel.W} : x ∈ (G.gridSpace s).1 ↔ (G.projectGrid s).1 (x ()) = x () := by
  refine ⟨?_, fun h => ⟨x, trivial, funext fun _ => h⟩⟩
  rintro ⟨y, -, rfl⟩
  exact (G.projectGrid_apply_twice s s _).trans (by rw [Set.inter_self]; rfl)
private theorem mapEnd_projectGrid_le {s : Set ι} {A S : M.Sub Unit} (h : ∀ i ∈ s, A.mapEnd (G.π i) ≤ S) :
    A.mapEnd (G.projectGrid s) ≤ S := by
  classical
  rw [projectGrid_eq_sum]
  refine Finset.sum_induction _ (fun f => A.mapEnd f ≤ S)
    (fun f g hf hg => (Sub.mapEnd_add_le f g A).trans (sup_le hf hg)) ((Sub.mapEnd_zero A).trans_le bot_le)
    fun i _ => ?_
  split_ifs with hi
  · exact h i hi
  · exact (Sub.mapEnd_zero A).trans_le bot_le
private theorem gridSpace_singleton (i : ι) : G.gridSpace {i} = Sub.mapEnd (G.π i) ⊤ := by rw [gridSpace, projectGrid_singleton]
private theorem mapEnd_product_le (s : Set ι) (f : M.toSubmoduleModel.endomorphismAlgebra) (A : M.Sub Unit) :
    A.mapEnd (G.projectGrid s * f) ≤ G.gridSpace s := (Sub.mapEnd_mul _ _ A).trans_le ((Sub.gc_mapEnd_comapEnd _).monotone_l le_top)
theorem gridSpace_mono {s s' : Set ι} (h : ∀ i ∈ s, G.π i ≠ 0 → i ∈ s') : G.gridSpace s ≤ G.gridSpace s' := by
  refine G.mapEnd_projectGrid_le fun i hi => ?_
  by_cases h₀ : G.π i = 0
  · rw [h₀, Sub.mapEnd_zero]
    exact bot_le
  · have := G.mapEnd_product_le s' (G.π i) ⊤
    rwa [projectGrid_mul_component, ite_eq_left (h i hi h₀)] at this
theorem gridSpace_univ : G.gridSpace Set.univ = ⊤ := by rw [gridSpace, projectGrid_univ, Sub.mapEnd_one]
theorem gridSpace_empty : G.gridSpace ∅ = ⊥ := bot_unique (G.mapEnd_projectGrid_le fun _ hi => hi.elim)
theorem gridSpace_inter (s s' : Set ι) : G.gridSpace (s ∩ s') = G.gridSpace s ⊓ G.gridSpace s' := by
  refine le_antisymm (le_inf (G.gridSpace_mono fun _ hi _ => hi.1) (G.gridSpace_mono fun _ hi _ => hi.2)) fun x hx => ?_
  rw [mem_gridSpace_iff, ← projectGrid_apply_twice, G.mem_gridSpace_iff.1 hx.2, G.mem_gridSpace_iff.1 hx.1]
theorem gridSpace_le {s : Set ι} {S : M.Sub Unit} (h : ∀ i ∈ s, G.gridSpace {i} ≤ S) : G.gridSpace s ≤ S :=
  G.mapEnd_projectGrid_le fun i hi => G.gridSpace_singleton i ▸ h i hi
theorem mapEnd_gridSpace_le {s : Set ι} {S : M.Sub Unit} {f : M.toSubmoduleModel.endomorphismAlgebra} (h : ∀ i ∈ s, (G.gridSpace {i}).mapEnd f ≤ S) :
    (G.gridSpace s).mapEnd f ≤ S :=
  (Sub.gc_mapEnd_comapEnd f _ _).2 (G.gridSpace_le fun i hi => (Sub.gc_mapEnd_comapEnd f _ _).1 (h i hi))
end GridProjections
end LinearSystems.Coordinates.GaussianGrid
end

-- Project 11 · P.M19143 · lines 7–18
section
open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
namespace LinearSystems.Coordinates.GaussianGrid.DualWeights
open ValuedSpace SubmoduleModel

variable {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ}

omit [DecidableEq ι] in
theorem dualWeight_one (p : ℕ) (a : WittCoordinates.WittMultiIndex dep) : WittCoordinates.dualIndexWeight p 1 a = ∑ β, (a β : ℝ) / (p : ℝ) ^ β.1.2 := by
  rw [WittCoordinates.dualIndexWeight, Finsupp.weight_eq_sum]
  exact Finset.sum_congr rfl fun β _ => by rw [nsmul_eq_mul, Pi.one_apply, mul_one_div]
end LinearSystems.Coordinates.GaussianGrid.DualWeights
end

-- Project 11 · P.M41727 · lines 11, 18–21, 26–30, 35
section
namespace LinearSystems.Coordinates
namespace LatticeExpression
variable {α β γ : Type}
instance : Max (LatticeExpression α) := ⟨sup⟩
instance : Min (LatticeExpression α) := ⟨inf⟩
def substitute (f : α → LatticeExpression β) : LatticeExpression α → LatticeExpression β
  | atom a => f a
  | sup x y => sup (x.substitute f) (y.substitute f)
  | inf x y => inf (x.substitute f) (y.substitute f)
def map (f : α → β) (x : LatticeExpression α) : LatticeExpression β := x.substitute fun a => atom (f a)
def joinList (x₀ : LatticeExpression α) (l : List (LatticeExpression α)) : LatticeExpression α := l.foldr sup x₀
end LatticeExpression
end LinearSystems.Coordinates
end

-- Project 11 · P.M31216 · lines 10–15, 63, 114–122
section
open Filter MeasureTheory
open scoped NNReal BigOperators
namespace PrimeGeometry.Estimates
open LinearSystems LinearSystems.ValuedSpace LinearSystems.SubmoduleModel
open LinearSystems.Coordinates (LatticeExpression)
variable {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ}
def relaxAtom (e : ℝ) : Constraint ι (ι → ℤ) → Constraint ι (ι → ℤ)
  | .t z T θ => .t z T (θ + e)
  | .c ω γ => .c ω (γ - e)
def polynomialConstraint (p : ℕ) [Fact p.Prime] (dep : ι → ℕ) (N N' : ℝ) :
    LatticeExpression (Constraint ι (ι → ℤ)) → Submodule (PrimeFieldClosure p) (CoordPolynomial (PrimeFieldClosure p) dep)
  | .atom (.t z T θ) => translatedWeightAbove dep (PrimeFieldClosure p) (integerWittPoint p (PrimeFieldClosure p) z) (indicatorWeight T) (θ * N) ⊓ weightBelow p dep (PrimeFieldClosure p) 1 N'
  | .atom (.c ω γ) => weightBelow p dep (PrimeFieldClosure p) (fun l => (ω l : ℝ)) (γ * N) ⊓ weightBelow p dep (PrimeFieldClosure p) 1 N'
  | .sup x y => polynomialConstraint p dep N N' x ⊓ polynomialConstraint p dep N N' y
  | .inf x y => polynomialConstraint p dep N N' x ⊔ polynomialConstraint p dep N N' y
end PrimeGeometry.Estimates
end

-- Project 11 · P.M67108 · lines 18, 26–28
section
namespace PrimeGeometry.Estimates
variable {ι V : Type}
def thresholdJoin (w : V) (ws : List V) (T : Finset ι) (x : ℝ) : LatticeExpression (Constraint ι V) :=
  .joinList (.atom (.t w T x)) (ws.map fun v => .atom (.t v T x))
end PrimeGeometry.Estimates
end

-- Project 11 · P.M57609 · lines 3–8, 27–32, 69–90, 111–114, 130
section
open Filter MeasureTheory
open scoped NNReal BigOperators
namespace PrimeGeometry.Estimates
open LinearSystems LinearSystems.ValuedSpace LinearSystems.SubmoduleModel
open LinearSystems.Coordinates (LatticeExpression)
def ShiftAndUnits : Prop := ∀ (p : ℕ) [Fact p.Prime] (ι : Type) [Fintype ι] [DecidableEq ι] (dep : ι → ℕ)
  (Z : GradedWittAction p dep), (∀ (a : WittMultiIndex dep) t u, Z.G.π u * Z.ϱ (MvPolynomial.monomial a 1) * Z.G.π t ≠ 0 →
    ∀ ω : ι → ℝ, weightedCoordinateSum p ω u = weightedCoordinateSum p ω t + dualIndexWeight p ω a) ∧
  ∀ φ, MvPolynomial.constantCoeff φ = 1 → IsUnit (Z.ϱ φ)
def ProjectionInput : Prop := ∀ (p : ℕ) [Fact p.Prime] (ι : Type) [Fintype ι] [DecidableEq ι] (dep : ι → ℕ)
  (Z : GradedWittAction p dep) (h : ℕ), Nonempty (Z.CoefficientProjections h)
def BoxKernelEstimate : Prop := ForAllScaledModels fun _ _ _ _ _ dep n a e σ S b P => gaussianMassConstant dep n a e - 3 / 2 * b / σ ≤
  subspaceLength (S.Z.box (P.Δ + 3) (2 * P.Δ + 3)) - subspaceLength (S.Z.box (P.Δ + 3) (2 * P.Δ + 3) ⊓ S.Z.kernel ⌈P.N⌉₊)
def LowWeightVanishing : Prop := ForAllScaledModels fun p _ ι _ _ dep _ _ e _ S _ P => ∀ (ρ : S.Z.CoefficientProjections ⌈P.N⌉₊) z
  (K : LatticeExpression (Constraint ι (ι → ℤ))) (U : S.Z.N.Sub Unit), K.everyAtom admissible → weightBelow p dep (PrimeFieldClosure p) 1 ((1 - e) * P.N) ≤
    polynomialConstraint p dep P.N ((1 - e) * P.N) (K.map (relaxAtom e) ⊓ .atom (.t z Finset.univ (2 * e))) →
  U ≤ S.Z.G.gridSpace {t | weightedCoordinateSum p 1 t ≤ 2 * e * P.N} → U.mapEnd (S.Z.ϱ (S.E z)) ≤ K.eval S.Z.liftedAtom →
  ∀ a : WittMultiIndex dep, dualIndexWeight p 1 a < (1 - e) * P.N → U.mapEnd (ρ.π a) = ⊥
def TranslatedSpanInput : Prop := ∀ (p : ℕ) [Fact p.Prime] (ι : Type) [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) π E,
  WittDualityData p dep (PrimeFieldClosure p) π E → ∀ (N x : ℝ) (z : ι → ℤ) (ws : List (ι → ℤ)) (T : Finset ι), 0 < N → N ≤ p →
  (∀ F ∈ weightBelow p dep (PrimeFieldClosure p) 1 N, (∀ w ∈ ws, F ∈ translatedWeightAbove dep (PrimeFieldClosure p) (integerWittPoint p (PrimeFieldClosure p) w) (indicatorWeight T) x) →
    ev (PrimeFieldClosure p) dep (integerWittPoint p (PrimeFieldClosure p) z) F = 0) →
  E z ∈ (⨆ w ∈ ws, (Coordinates.WittCoordinates.dualWeightLE p dep (PrimeFieldClosure p) (indicatorWeight T) x).map (LinearMap.mulLeft (PrimeFieldClosure p) (E w))) ⊔
    Coordinates.WittCoordinates.dualWeightGE p dep (PrimeFieldClosure p) 1 N
def RelativeUpperBound : Prop := ForAllScaledModels fun p _ _ _ _ dep _ _ e σ S b P => ∀ z w ws T T' (x x' : ℝ), T.Nonempty → T ⊆ T' →
  (∀ F ∈ weightBelow p dep (PrimeFieldClosure p) 1 ((1 + e) * P.N), (∀ v ∈ w :: ws, F ∈ translatedWeightAbove dep (PrimeFieldClosure p) (integerWittPoint p (PrimeFieldClosure p) v) (indicatorWeight T) (x * P.N)) →
    ev (PrimeFieldClosure p) dep (integerWittPoint p (PrimeFieldClosure p) z) F = 0) →
  ValuedLattice.rel (originalAtom S.X.toGaussianModel P (.t z T' x')) ((thresholdJoin w ws T (x + x' + e)).eval (originalAtom S.X.toGaussianModel P)) ≤ 5 * b / σ
def RelativeLowerBound : Prop := ForAllScaledModels fun p _ ι _ _ dep n a e σ S b P => ∀ z T (x : ℝ) (K : LatticeExpression (Constraint ι (ι → ℤ))),
  T.Nonempty → e ≤ x → K.everyAtom admissible → weightBelow p dep (PrimeFieldClosure p) 1 ((1 - e) * P.N) ≤
    polynomialConstraint p dep P.N ((1 - e) * P.N) (K.map (relaxAtom e) ⊓ .atom (.t z Finset.univ (2 * e))) →
  gaussianMassConstant dep n a e - (leafCount K + 1) * (5 * b / σ) ≤
    ValuedLattice.rel (originalAtom S.X.toGaussianModel P (.t z T x)) (K.eval (originalAtom S.X.toGaussianModel P))
def UpperBoundInput : Prop :=
  ScaleInequalities → ShiftAndUnits → LiftLengthInput → LiftWeights → LiftThresholds → LiftedWordBound → TranslatedSpanInput → RelativeUpperBound
def LowerBoundInput : Prop := ScaleInequalities → ShiftAndUnits → LiftLengthInput → LiftWeights → ProjectionInput → LiftThresholds → LiftedWordBound →
  BoxKernelEstimate → LowWeightVanishing → RelativeLowerBound
end PrimeGeometry.Estimates
end

end RationalAbcReading.LocalGeometry
