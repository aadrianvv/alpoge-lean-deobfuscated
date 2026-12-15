import RationalAbc.LocalEstimate.RelativeDuality

/-!
# Low-weight coefficients vanish on the constrained intersection

Project 11, P.M79791. Reading of Alpöge–Anonymous–Claude.
Test each coefficient projection by an arbitrary linear functional.
The resulting polynomial records all tests at once. Modulo terms
of weight at least the cutoff, the action corresponds to multiplying
this polynomial. The duality data then turn each point condition
and each weight cut into a vanishing pairing. Induction on the
constraint expression interchanges joins and meets.

The final theorem assumes scale and lift-weight estimates. It takes
the coefficient projections as data. The proof cancels a factor
with constant coefficient one by isolating a term of minimum weight.
-/

noncomputable section
namespace RationalAbcReading.LocalGeometry
open scoped BigOperators NNReal
namespace PrimeGeometry.Estimates
open LinearSystems LinearSystems.SubmoduleModel MvPolynomial
open LinearSystems.Coordinates (LatticeExpression)
open LinearSystems.Coordinates.GaussianGrid (PrimeFieldClosure GaussianModel BoxParameters slotLevel coordinatesOverSlots)
open LinearSystems.Coordinates.WittCoordinates (WittMultiIndex Coordinate CoordPolynomial truncatedSpace TruncatedDual truncatedAnnihilator dualIndexWeight dualWeightLE dualWeightGE WittDualityData weightBelow translatedWeightAbove indicatorWeight integerWittPoint)

section Degrees
variable {p : ℕ} {ι : Type} {dep : ι → ℕ}

private theorem dualWeight_eq_sum [Fintype ι] [DecidableEq ι] (ω : ι → ℝ) (a : WittMultiIndex dep) :
    dualIndexWeight p ω a = ∑ l, ω l * dualIndexWeight p (indicatorWeight {l}) a := by
  simp only [dualIndexWeight, Finsupp.weight_apply, Finsupp.sum, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun β _ => ?_
  rw [Finset.sum_eq_single β.1.1 (fun l _ hl => by simp [indicatorWeight, Ne.symm hl]) (by simp)]
  simp only [indicatorWeight, Finset.mem_singleton, ↓reduceIte, nsmul_eq_mul]
  ring

private theorem dualWeight_nonneg (a : WittMultiIndex dep) : 0 ≤ dualIndexWeight p 1 a := by
  simp only [dualIndexWeight, Finsupp.weight_apply, Finsupp.sum, Pi.one_apply, nsmul_eq_mul]
  exact Finset.sum_nonneg fun β _ => by positivity

private theorem dualWeight_pos [Fact p.Prime] {a : WittMultiIndex dep} (ha : a ≠ 0) : 0 < dualIndexWeight p 1 a := by
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  simp only [dualIndexWeight, Finsupp.weight_apply, Finsupp.sum, Pi.one_apply, nsmul_eq_mul]
  obtain ⟨β, hβ⟩ := Finsupp.support_nonempty_iff.2 ha
  refine Finset.sum_pos (fun β hβ => ?_) ⟨β, hβ⟩
  have : 0 < a β := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.1 hβ)
  positivity

private theorem mul_mem_dualWeightGE {K : Type} [CommRing K] {N : ℝ} (φ : CoordPolynomial K dep) {g : CoordPolynomial K dep}
    (hg : g ∈ dualWeightGE p dep K 1 N) : φ * g ∈ dualWeightGE p dep K 1 N := by
  have hs : IsUpperSet {a : WittMultiIndex dep | N ≤ dualIndexWeight p 1 a} := fun a b hab ha => by
    obtain ⟨c, rfl⟩ := exists_add_of_le hab
    change N ≤ dualIndexWeight p 1 (a + c)
    simp only [dualIndexWeight, map_add]
    exact (show N ≤ dualIndexWeight p 1 a from ha).trans (le_add_of_nonneg_right (dualWeight_nonneg c))
  exact (restrictSupportIdeal K _ hs).mul_mem_left φ hg

private theorem cancel_mem_dualWeightGE [Fact p.Prime] {K : Type} [CommRing K] {N : ℝ} {u g : CoordPolynomial K dep}
    (hu : constantCoeff u = 1) (h : u * g ∈ dualWeightGE p dep K 1 N) : g ∈ dualWeightGE p dep K 1 N := by
  classical
  rw [dualWeightGE, mem_restrictSupport_iff] at h ⊢
  by_contra hne
  obtain ⟨a, ha, haN⟩ := Set.not_subset.1 hne
  obtain ⟨c, hc, hMinimum⟩ := (g.support.filter fun a => dualIndexWeight p 1 a < N).exists_min_image (dualIndexWeight p 1)
    ⟨a, Finset.mem_filter.2 ⟨ha, lt_of_not_ge haN⟩⟩
  obtain ⟨hcg, hSmall⟩ := Finset.mem_filter.1 hc
  have h0 : (u * g).coeff c = 0 := by
    by_contra h1
    exact absurd (h (mem_support_iff.2 h1)) (not_le.2 hSmall)
  rw [coeff_mul, Finset.sum_eq_single (0, c)] at h0
  · rw [← constantCoeff_eq, hu, one_mul] at h0
    exact mem_support_iff.1 hcg h0
  · rintro ⟨x, y⟩ hxy hne'
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hxy
    have hx : x ≠ 0 := by
      rintro rfl
      exact hne' (by simp_all)
    by_cases hy : g.coeff y = 0
    · rw [hy, mul_zero]
    · have hWeightAdd : dualIndexWeight p 1 (x + y) = dualIndexWeight p 1 x + dualIndexWeight p 1 y := map_add (Finsupp.weight _) x y
      have hlt : dualIndexWeight p 1 y < dualIndexWeight p 1 c := by
        rw [← hxy]
        change dualIndexWeight p 1 y < dualIndexWeight p 1 (x + y)
        linarith [dualWeight_pos (p := p) hx]
      exact absurd (hMinimum y (Finset.mem_filter.2 ⟨mem_support_iff.2 hy, hlt.trans hSmall⟩))
        (not_le.2 hlt)
  · intro h'
    exact absurd (Finset.HasAntidiagonal.mem_antidiagonal.2 (zero_add c)) h'

variable [Fintype ι] [DecidableEq ι]

private theorem gridWeight_eq_sum (ω : ι → ℝ) (t : Coordinate dep → ℕ) :
    weightedCoordinateSum p ω t = ∑ l, ω l * ∑ β ∈ coordinatesOverSlots dep {l}, coordinateWeight p t β := by
  simp only [weightedCoordinateSum, coordinatesOverSlots, Finset.mul_sum, Finset.mem_singleton]
  rw [← Finset.sum_fiberwise Finset.univ (fun β : Coordinate dep => β.1.1)]
  refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun β hβ => ?_
  rw [(Finset.mem_filter.1 hβ).2]

private theorem dualWeight_eq_gridWeight {a : WittMultiIndex dep} {t : Coordinate dep → ℕ}
    (h : ∀ l, dualIndexWeight p (indicatorWeight {l}) a = ∑ β ∈ coordinatesOverSlots dep {l}, coordinateWeight p t β) (ω : ι → ℝ) :
    dualIndexWeight p ω a = weightedCoordinateSum p ω t := by
  rw [dualWeight_eq_sum, gridWeight_eq_sum]
  exact Finset.sum_congr rfl fun l _ => by rw [h l]

private theorem gridWeight_indicator_sum (T : Finset ι) (t : Coordinate dep → ℕ) :
    weightedCoordinateSum p (indicatorWeight T) t = ∑ β ∈ coordinatesOverSlots dep T, coordinateWeight p t β := by
  simp [weightedCoordinateSum, coordinatesOverSlots, indicatorWeight, Finset.sum_filter]
end Degrees

section CoefficientProjections
variable {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ}
  {Z : GradedWittAction p dep} {h : ℕ}

private def coefficientPolynomial (ρ : Z.CoefficientProjections h) (f : Module.Dual (PrimeFieldClosure p) Z.N.toSubmoduleModel.W) (v : Z.N.toSubmoduleModel.W) :
    CoordPolynomial (PrimeFieldClosure p) dep :=
  AddMonoidAlgebra.ofCoeff (Finsupp.mapRange (fun g : Z.N.toSubmoduleModel.endomorphismAlgebra => f (g.1 v)) (by simp) ρ.π)

private theorem coeff_coefficientPolynomial (ρ : Z.CoefficientProjections h) (f : Module.Dual (PrimeFieldClosure p) Z.N.toSubmoduleModel.W)
    (v : Z.N.toSubmoduleModel.W) (a : WittMultiIndex dep) : (coefficientPolynomial ρ f v).coeff a = f ((ρ.π a).1 v) := rfl

private theorem coefficientPolynomial_add (ρ : Z.CoefficientProjections h) (f : Module.Dual (PrimeFieldClosure p) Z.N.toSubmoduleModel.W)
    (v w : Z.N.toSubmoduleModel.W) :
    coefficientPolynomial ρ f (v + w) = coefficientPolynomial ρ f v + coefficientPolynomial ρ f w := by
  ext a
  simp [coeff_coefficientPolynomial]

private theorem coefficientPolynomial_smul (ρ : Z.CoefficientProjections h) (f : Module.Dual (PrimeFieldClosure p) Z.N.toSubmoduleModel.W) (c : PrimeFieldClosure p)
    (v : Z.N.toSubmoduleModel.W) : coefficientPolynomial ρ f (c • v) = C c * coefficientPolynomial ρ f v := by
  ext a
  simp [coeff_coefficientPolynomial, coeff_C_mul]

private theorem action_X_sub_mem (ρ : Z.CoefficientProjections h) (f : Module.Dual (PrimeFieldClosure p) Z.N.toSubmoduleModel.W)
    (v : Z.N.toSubmoduleModel.W) {N : ℝ} (hN : N ≤ h) (β : Coordinate dep) :
    coefficientPolynomial ρ f ((Z.ϱ (X β)).1 v) - X β * coefficientPolynomial ρ f v ∈ dualWeightGE p dep (PrimeFieldClosure p) 1 N := by
  classical
  rw [dualWeightGE, mem_restrictSupport_iff]
  intro a ha
  by_contra hlt
  refine mem_support_iff.1 ha ?_
  have hl := congrArg (fun g : Z.N.toSubmoduleModel.endomorphismAlgebra => f (g.1 v))
    (ρ.linear β a ((le_of_lt (not_le.1 hlt)).trans hN))
  simp only [Subalgebra.coe_mul, Module.End.mul_apply] at hl
  rw [coeff_sub, coeff_coefficientPolynomial, hl, coeff_X_mul']
  by_cases hβ : a β = 0
  · simp [hβ]
  · simp [hβ, coeff_coefficientPolynomial]

private theorem action_sub_mem (ρ : Z.CoefficientProjections h) (f : Module.Dual (PrimeFieldClosure p) Z.N.toSubmoduleModel.W) {N : ℝ}
    (hN : N ≤ h) (φ : CoordPolynomial (PrimeFieldClosure p) dep) :
    ∀ v, coefficientPolynomial ρ f ((Z.ϱ φ).1 v) - φ * coefficientPolynomial ρ f v ∈ dualWeightGE p dep (PrimeFieldClosure p) 1 N := by
  induction φ using MvPolynomial.induction_on with
  | C c =>
    intro v
    have hc : Z.ϱ (C c) = algebraMap (PrimeFieldClosure p) Z.N.toSubmoduleModel.endomorphismAlgebra c := by
      rw [← MvPolynomial.algebraMap_eq]
      exact Z.ϱ.commutes c
    rw [hc, show (algebraMap (PrimeFieldClosure p) Z.N.toSubmoduleModel.endomorphismAlgebra c).1 v = c • v from rfl, coefficientPolynomial_smul,
      sub_self]
    exact zero_mem _
  | add φ ψ hφ hψ =>
    intro v
    rw [map_add, Subalgebra.coe_add, LinearMap.add_apply, coefficientPolynomial_add]
    convert add_mem (hφ v) (hψ v) using 1
    ring
  | mul_X φ β hφ =>
    intro v
    rw [map_mul, Subalgebra.coe_mul, Module.End.mul_apply]
    convert add_mem (hφ ((Z.ϱ (X β)).1 v)) (mul_mem_dualWeightGE φ (action_X_sub_mem ρ f v hN β))
      using 1
    ring

private theorem pair_action {π : ∀ N : ℝ, CoordPolynomial (PrimeFieldClosure p) dep →ₗ[PrimeFieldClosure p] TruncatedDual p dep (PrimeFieldClosure p) N}
    {E : (ι → ℤ) → CoordPolynomial (PrimeFieldClosure p) dep} (hd : WittDualityData p dep (PrimeFieldClosure p) π E) (ρ : Z.CoefficientProjections h)
    (f : Module.Dual (PrimeFieldClosure p) Z.N.toSubmoduleModel.W) {N : ℝ} (hN : N ≤ h) (hBelowPrime : N ≤ p) (φ : CoordPolynomial (PrimeFieldClosure p) dep)
    (v : Z.N.toSubmoduleModel.W) : π N (coefficientPolynomial ρ f ((Z.ϱ φ).1 v)) = π N (φ * coefficientPolynomial ρ f v) := by
  rw [← sub_eq_zero, ← map_sub, ← LinearMap.mem_ker, hd.ker N hBelowPrime]
  exact action_sub_mem ρ f hN φ v

private theorem coefficientPolynomial_support (ρ : Z.CoefficientProjections h) (f : Module.Dual (PrimeFieldClosure p) Z.N.toSubmoduleModel.W)
    {s : Set (Coordinate dep → ℕ)} {x : Unit → Z.N.toSubmoduleModel.W} (hx : x ∈ (Z.G.gridSpace s).1) {Q : Set (WittMultiIndex dep)}
    (hQ : ∀ a, ∀ t ∈ s, (∀ ω : ι → ℝ, dualIndexWeight p ω a = weightedCoordinateSum p ω t) → a ∈ Q) :
    coefficientPolynomial ρ f (x ()) ∈ restrictSupport (PrimeFieldClosure p) Q := by
  classical
  rw [mem_restrictSupport_iff]
  intro a ha
  by_contra hOutside
  refine mem_support_iff.1 ha ?_
  have h0 : ρ.π a * Z.G.projectGrid s = 0 := by
    simp only [LinearSystems.Coordinates.GaussianGrid.GridProjections.projectGrid, Finsupp.sum, Finset.mul_sum]
    refine Finset.sum_eq_zero fun t _ => ?_
    split_ifs with ht
    · by_contra hne
      exact hOutside (hQ a t ht (dualWeight_eq_gridWeight (ρ.degree a t hne)))
    · rw [mul_zero]
  obtain ⟨y, -, rfl⟩ := Submodule.mem_map.1 hx
  rw [coeff_coefficientPolynomial]
  change f ((ρ.π a).1 ((Z.G.projectGrid s).1 (y ()))) = 0
  rw [← Module.End.mul_apply, ← Subalgebra.coe_mul, h0]
  simp

private theorem pair_grid_eq_zero {π : ∀ N : ℝ, CoordPolynomial (PrimeFieldClosure p) dep →ₗ[PrimeFieldClosure p] TruncatedDual p dep (PrimeFieldClosure p) N}
    {E : (ι → ℤ) → CoordPolynomial (PrimeFieldClosure p) dep} (hd : WittDualityData p dep (PrimeFieldClosure p) π E) (ρ : Z.CoefficientProjections h)
    (f : Module.Dual (PrimeFieldClosure p) Z.N.toSubmoduleModel.W) {N : ℝ} (hBelowPrime : N ≤ p) {x : Unit → Z.N.toSubmoduleModel.W}
    (hx : x ∈ (Z.G.gridSpace {t | N ≤ weightedCoordinateSum p 1 t}).1) : π N (coefficientPolynomial ρ f (x ())) = 0 := by
  rw [← LinearMap.mem_ker, hd.ker N hBelowPrime]
  exact coefficientPolynomial_support ρ f hx fun a t ht hat => by
    change N ≤ dualIndexWeight p 1 a
    rw [hat 1]
    exact ht
end CoefficientProjections

section Pairings
variable {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ}
  {π : ∀ N : ℝ, CoordPolynomial (PrimeFieldClosure p) dep →ₗ[PrimeFieldClosure p] TruncatedDual p dep (PrimeFieldClosure p) N} {E : (ι → ℤ) → CoordPolynomial (PrimeFieldClosure p) dep}

private theorem point_pairing_eq_zero (hd : WittDualityData p dep (PrimeFieldClosure p) π E) {N : ℝ} (hBelowPrime : N ≤ p)
    (z : ι → ℤ) (T : Finset ι) (θ : ℝ) {g : CoordPolynomial (PrimeFieldClosure p) dep} (hg : g ∈ dualWeightLE p dep (PrimeFieldClosure p) (indicatorWeight T) θ)
    {F : CoordPolynomial (PrimeFieldClosure p) dep}
    (hF : F ∈ truncatedSpace p dep (PrimeFieldClosure p) N) (hVanishing : F ∈ translatedWeightAbove dep (PrimeFieldClosure p) (integerWittPoint p (PrimeFieldClosure p) z) (indicatorWeight T) θ) :
    π N (E z * g) ⟨F, hF⟩ = 0 := by
  have hmem : π N (E z * g) ∈
      truncatedAnnihilator p dep (PrimeFieldClosure p) N (translatedWeightAbove dep (PrimeFieldClosure p) (integerWittPoint p (PrimeFieldClosure p) z) (indicatorWeight T) θ) := by
    rw [← hd.map_point N hBelowPrime z T θ]
    exact Submodule.mem_map_of_mem
      (Submodule.mem_map_of_mem (f := LinearMap.mulLeft (PrimeFieldClosure p) (E z)) hg)
  exact (Submodule.mem_dualAnnihilator _).1 hmem ⟨F, hF⟩ hVanishing

private theorem weight_pairing_eq_zero (hd : WittDualityData p dep (PrimeFieldClosure p) π E) {N : ℝ} (hBelowPrime : N ≤ p)
    (τ : ι → ℝ) (hτ : ∀ l, 0 ≤ τ l) (γ : ℝ) {g : CoordPolynomial (PrimeFieldClosure p) dep} (hg : g ∈ dualWeightGE p dep (PrimeFieldClosure p) τ γ)
    {F : CoordPolynomial (PrimeFieldClosure p) dep}
    (hF : F ∈ truncatedSpace p dep (PrimeFieldClosure p) N) (hBelow : F ∈ weightBelow p dep (PrimeFieldClosure p) τ γ) : π N g ⟨F, hF⟩ = 0 := by
  have hmem : π N g ∈ truncatedAnnihilator p dep (PrimeFieldClosure p) N (weightBelow p dep (PrimeFieldClosure p) τ γ) := by
    rw [← hd.map_weight N hBelowPrime τ hτ γ]
    exact Submodule.mem_map_of_mem hg
  exact (Submodule.mem_dualAnnihilator _).1 hmem ⟨F, hF⟩ hBelow

omit [Fintype ι] in -- truncatedSpace abbreviates weightBelow at weight 1.
private theorem polynomialConstraint_le_truncatedSpace (N N' : ℝ) (K : LatticeExpression (Constraint ι (ι → ℤ))) :
    polynomialConstraint p dep N N' K ≤ weightBelow p dep (PrimeFieldClosure p) 1 N' := by
  induction K with
  | atom l => cases l <;> exact inf_le_right
  | sup x y ihx _ => exact inf_le_left.trans ihx
  | inf x y ihx ihy => exact sup_le ihx ihy

variable {Ω : ValuedSpace.{0} (PrimeFieldClosure p)} {κ : ℝ} {X : GaussianModel p Ω (slotLevel dep) κ} {P : BoxParameters} {η : ℝ}
  {liftData : PointedWittLift X P η E} {h : ℕ}

private theorem pair_constraints_eq_zero (hd : WittDualityData p dep (PrimeFieldClosure p) π E) (ρ : liftData.CoefficientProjections h)
    (f : Module.Dual (PrimeFieldClosure p) liftData.N.toSubmoduleModel.W) {e : ℝ} (hCutoff : (1 - e) * P.N ≤ h) (hBelowPrime : (1 - e) * P.N ≤ p)
    (hO : liftData.L.lift (X.boundarySpace P) ≤ liftData.G.gridSpace {t | (1 - e) * P.N ≤ weightedCoordinateSum p 1 t})
    (hc : ∀ (ω : ι → ℝ≥0) (γ : ℝ), (∀ l, ω l ≤ 1) → liftData.L.lift (originalAtom X P (.c ω γ)) ≤
      liftData.G.gridSpace {t | (γ - e) * P.N ≤ weightedCoordinateSum p (fun l => ω l) t ∨
        (1 - e) * P.N ≤ weightedCoordinateSum p 1 t})
    (hT : ∀ T : Finset ι, ((coordinatesOverSlots dep T).card : ℝ) * (P.Δ - 6) ≤ e * P.N)
    (K : LatticeExpression (Constraint ι (ι → ℤ))) :
    K.everyAtom admissible → ∀ x ∈ (K.eval liftData.liftedAtom).1, ∀ F (hF : F ∈ truncatedSpace p dep (PrimeFieldClosure p) ((1 - e) * P.N)),
      F ∈ polynomialConstraint p dep P.N ((1 - e) * P.N) (K.map (relaxAtom e)) →
        π _ (coefficientPolynomial ρ f (x ())) ⟨F, hF⟩ = 0 := by
  induction K with
  | atom l =>
    intro hK x hx F hF hAdmissiblePoly
    cases l with
    | t z T θ =>
      have hx' : x ∈ ((liftData.G.gridSpace {t | ∑ β ∈ coordinatesOverSlots dep T, (coordinateWeight p t β - P.Δ + 6) ≤
        θ * P.N}).mapEnd (liftData.ϱ (E z))).1 ⊔ (liftData.L.lift (X.boundarySpace P)).1 := hx
      obtain ⟨y, hy, o, ho, rfl⟩ := Submodule.mem_sup.1 hx'
      obtain ⟨w, hw, rfl⟩ := Submodule.mem_map.1 hy
      have hBoth : F ∈ translatedWeightAbove dep (PrimeFieldClosure p) (integerWittPoint p (PrimeFieldClosure p) z) (indicatorWeight T) ((θ + e) * P.N) ⊓
        weightBelow p dep (PrimeFieldClosure p) 1 ((1 - e) * P.N) := hAdmissiblePoly
      have hVanishing := (Submodule.mem_inf.1 hBoth).1
      change π _ (coefficientPolynomial ρ f ((liftData.ϱ (E z)).1 (w ()) + o ())) ⟨F, hF⟩ = 0
      rw [coefficientPolynomial_add, map_add, LinearMap.add_apply, pair_grid_eq_zero hd ρ f hBelowPrime (hO ho),
        LinearMap.zero_apply, add_zero, pair_action hd ρ f hCutoff hBelowPrime]
      refine point_pairing_eq_zero hd hBelowPrime z T _ ?_ hF hVanishing
      refine coefficientPolynomial_support ρ f hw fun a t ht hat => ?_
      change dualIndexWeight p (indicatorWeight T) a ≤ (θ + e) * P.N
      have ht' : ∑ β ∈ coordinatesOverSlots dep T, (coordinateWeight p t β - P.Δ + 6) ≤ θ * P.N := ht
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, Finset.sum_const,
        nsmul_eq_mul, nsmul_eq_mul] at ht'
      rw [hat, gridWeight_indicator_sum]
      have hSlack := hT T
      rw [mul_sub] at hSlack
      rw [add_mul]
      linarith
    | c ω γ =>
      have hBoth : F ∈ weightBelow p dep (PrimeFieldClosure p) (fun l => (ω l : ℝ)) ((γ - e) * P.N) ⊓
        weightBelow p dep (PrimeFieldClosure p) 1 ((1 - e) * P.N) := hAdmissiblePoly
      have hCut := (Submodule.mem_inf.1 hBoth).1
      have hg := coefficientPolynomial_support ρ f (hc ω γ hK hx) (Q := {a | (γ - e) * P.N ≤
        dualIndexWeight p (fun l => (ω l : ℝ)) a} ∪ {a | (1 - e) * P.N ≤ dualIndexWeight p 1 a}) fun a t ht hat => by
          rcases ht with ht | ht
          · exact Or.inl (show (γ - e) * P.N ≤ dualIndexWeight p (fun l => (ω l : ℝ)) a by rw [hat]; exact ht)
          · exact Or.inr (show (1 - e) * P.N ≤ dualIndexWeight p 1 a by rw [hat]; exact ht)
      rw [restrictSupport_eq_span, Set.image_union, Submodule.span_union, ← restrictSupport_eq_span,
        ← restrictSupport_eq_span] at hg
      obtain ⟨g, hg, g', hg', hgg⟩ := Submodule.mem_sup.1 hg
      have hHighKilled : π ((1 - e) * P.N) g' = 0 := by
        rw [← LinearMap.mem_ker, hd.ker _ hBelowPrime]
        exact hg'
      rw [← hgg, map_add, hHighKilled, add_zero]
      exact weight_pairing_eq_zero hd hBelowPrime _ (fun l => (ω l).2) _ hg hF hCut
  | sup x y ihx ihy =>
    intro hK v hMember F hF hAdmissiblePoly
    have hv' : v ∈ (x.eval liftData.liftedAtom).1 ⊔ (y.eval liftData.liftedAtom).1 := hMember
    have hBoth : F ∈ polynomialConstraint p dep P.N ((1 - e) * P.N) (x.map (relaxAtom e)) ⊓
      polynomialConstraint p dep P.N ((1 - e) * P.N) (y.map (relaxAtom e)) := hAdmissiblePoly
    obtain ⟨v₁, hv₁, v₂, hv₂, rfl⟩ := Submodule.mem_sup.1 hv'
    change π _ (coefficientPolynomial ρ f (v₁ () + v₂ ())) ⟨F, hF⟩ = 0
    rw [coefficientPolynomial_add, map_add, LinearMap.add_apply,
      ihx hK.1 v₁ hv₁ F hF (Submodule.mem_inf.1 hBoth).1,
      ihy hK.2 v₂ hv₂ F hF (Submodule.mem_inf.1 hBoth).2, add_zero]
  | inf x y ihx ihy =>
    intro hK v hMember F hF hAdmissiblePoly
    have hv' : v ∈ (x.eval liftData.liftedAtom).1 ⊓ (y.eval liftData.liftedAtom).1 := hMember
    have hBoth : F ∈ polynomialConstraint p dep P.N ((1 - e) * P.N) (x.map (relaxAtom e)) ⊔
      polynomialConstraint p dep P.N ((1 - e) * P.N) (y.map (relaxAtom e)) := hAdmissiblePoly
    obtain ⟨F₁, hF₁, F₂, hF₂, rfl⟩ := Submodule.mem_sup.1 hBoth
    have h₁ := polynomialConstraint_le_truncatedSpace _ _ _ hF₁
    have h₂ := polynomialConstraint_le_truncatedSpace _ _ _ hF₂
    rw [show (⟨F₁ + F₂, hF⟩ : truncatedSpace p dep (PrimeFieldClosure p) ((1 - e) * P.N)) = ⟨F₁, h₁⟩ + ⟨F₂, h₂⟩ from rfl,
      map_add, ihx hK.1 v (Submodule.mem_inf.1 hv').1 F₁ h₁ hF₁,
      ihy hK.2 v (Submodule.mem_inf.1 hv').2 F₂ h₂ hF₂, add_zero]
end Pairings

theorem low_weight_projection_vanishes : LowWeightInput := by
  intro scale weightBounds p _ ι _ _ dep n a e σ S ρ z K U hK hConstraint hU hUK c hc
  obtain ⟨h80, hDegree, h2, hScale, -, -, hSize, -⟩ := scale _ n a e σ _ S.sizes rfl
  obtain ⟨-, -, -, hO, hWeightCut⟩ := weightBounds p ι dep n a e σ S
  obtain ⟨π, hd⟩ := S.dist
  set P := boxParameters (Fintype.card (Coordinate dep)) n a e σ
  have hb : (1 : ℝ) ≤ Fintype.card (Coordinate dep) := by exact_mod_cast S.sizes.blocks
  have hn : (1 : ℝ) ≤ n := by exact_mod_cast S.sizes.order
  have he := S.sizes.tolerance
  have hBlocks : (1 : ℝ) ≤ Fintype.card (Coordinate dep) * n := one_le_mul_of_one_le_of_one_le hb hn
  have hσ : 1 ≤ σ := by linarith
  have hNonneg : 0 ≤ P.N := by linarith
  have heN : 0 ≤ e * P.N := mul_nonneg he.1.le hNonneg
  have hN1 : (1 - e) * P.N ≤ P.N := by linarith [sub_mul 1 e P.N]
  have hBelowPrime : (1 - e) * P.N ≤ p := by linarith [S.prime, le_self_pow₀ hσ (by norm_num : (3 : ℕ) ≠ 0)]
  have hCutoff : (1 - e) * P.N ≤ (⌈P.N⌉₊ : ℕ) := hN1.trans (Nat.le_ceil _)
  have hT : ∀ T : Finset ι, ((coordinatesOverSlots dep T).card : ℝ) * (P.Δ - 6) ≤ e * P.N := fun T => by
    have hcard : ((coordinatesOverSlots dep T).card : ℝ) ≤ Fintype.card (Coordinate dep) := by
      exact_mod_cast Finset.card_le_univ _
    have hDelta : 0 ≤ P.Δ := by linarith
    nlinarith [mul_le_mul_of_nonneg_right hcard hDelta, (coordinatesOverSlots dep T).card.cast_nonneg (α := ℝ)]
  rw [eq_bot_iff, Sub.le_iff_mem]
  intro y hy
  obtain ⟨x, hx, rfl⟩ := Submodule.mem_map.1 hy
  rw [Sub.mem_bot2]
  funext u
  change (ρ.π c).1 (x ()) = 0
  rw [← Module.forall_dual_apply_eq_zero_iff (PrimeFieldClosure p)]
  intro f
  have key : coefficientPolynomial ρ f (x ()) ∈ dualWeightGE p dep (PrimeFieldClosure p) 1 ((1 - e) * P.N) := by
    refine cancel_mem_dualWeightGE (hd.point_constant z) ?_
    rw [← hd.ker _ hBelowPrime, LinearMap.mem_ker]
    ext ⟨F, hF⟩
    have hF' : F ∈ polynomialConstraint p dep P.N ((1 - e) * P.N) (K.map (relaxAtom e)) ⊔
      (translatedWeightAbove dep (PrimeFieldClosure p) (integerWittPoint p (PrimeFieldClosure p) z) (indicatorWeight Finset.univ) (2 * e * P.N) ⊓
        weightBelow p dep (PrimeFieldClosure p) 1 ((1 - e) * P.N)) := hConstraint hF
    obtain ⟨F₁, hF₁, F₂, hF₂, rfl⟩ := Submodule.mem_sup.1 hF'
    have h₁ := polynomialConstraint_le_truncatedSpace _ _ _ hF₁
    rw [show (⟨F₁ + F₂, hF⟩ : truncatedSpace p dep (PrimeFieldClosure p) ((1 - e) * P.N)) = ⟨F₁, h₁⟩ + ⟨F₂, hF₂.2⟩ from rfl,
      map_add, LinearMap.zero_apply]
    have hg : coefficientPolynomial ρ f (x ()) ∈ dualWeightLE p dep (PrimeFieldClosure p) (indicatorWeight Finset.univ) (2 * e * P.N) :=
      coefficientPolynomial_support ρ f (hU hx) fun a t ht hat => by
        change dualIndexWeight p (indicatorWeight Finset.univ) a ≤ 2 * e * P.N
        have h1 : indicatorWeight (Finset.univ : Finset ι) = 1 := funext fun l => by simp [indicatorWeight]
        rw [hat, h1]
        exact ht
    rw [point_pairing_eq_zero hd hBelowPrime z Finset.univ _ hg hF₂.2 hF₂.1, add_zero,
      ← pair_action hd ρ f hCutoff hBelowPrime]
    exact pair_constraints_eq_zero hd ρ f hCutoff hBelowPrime hO hWeightCut hT K hK _
      (hUK (Submodule.mem_map_of_mem hx)) F₁ h₁ hF₁
  by_contra hne
  exact not_le.2 hc (((mem_restrictSupport_iff (PrimeFieldClosure p)).1 key)
    (mem_support_iff.2 (by rwa [coeff_coefficientPolynomial])))

end PrimeGeometry.Estimates

end RationalAbcReading.LocalGeometry
