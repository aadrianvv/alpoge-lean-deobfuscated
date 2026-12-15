import RationalAbc.LocalEstimate.GeometryLattices
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Adding local costs over prime divisors

Project 11, P.M22911 and P.M87996. Reading of Alpöge–Anonymous–Claude.
At a prime ℓ the shift is φ times the exponent of ℓ in m. Multiplying
the local inequality by log ℓ and summing gives an upper bound with
coefficient φ log m. The lower bound can lose one defect per prime.

Fix a prime q. For pairwise coprime m avoiding q, all these losses together
fit inside the total defect away from q. At q itself use the local height
to correct the degree, producing the potential inequality with constant 4.
The single-place inequalities and degree facts are explicit inputs.
-/

noncomputable section

namespace RationalAbcReading.LocalGeometry

open scoped NNReal ENNReal BigOperators
namespace PrimeCosts
open LinearSystems LinearSystems.ValuedLattice

/-- The part of the arithmetic model inspected by the cost calculation.
The shifted relative index at a single prime is provided before any
factorization. The order of the arguments X and Y matters. -/
structure Places where
  space : Type
  [lattice : CompleteValuedLattice space]
  regular : space → Prop
  defectIndex : Nat.Primes → space → space → ℝ≥0∞
  point : Nat.Primes → Type
  height : ∀ q, space → point q → ℝ
  shifted : Nat.Primes → ℝ → space → space → ℝ≥0∞
  -- P.M78307:39–46 and the monotonicity used at P.M87996:49–53.
  scaled_le : ∀ ℓ {φ : ℝ}, 0 ≤ φ → ∀ x y, (shifted ℓ φ x y).toReal ≤ φ * rel x y
  triangle : ∀ ℓ {φ : ℝ}, 0 ≤ φ → ∀ x y z, (shifted ℓ φ x z).toReal ≤
    (shifted ℓ φ x y).toReal + (shifted ℓ φ y z).toReal
  mono : ∀ ℓ {φ φ' : ℝ}, 0 ≤ φ → φ ≤ φ' → ∀ x y,
    (shifted ℓ φ x y).toReal ≤ (shifted ℓ φ' x y).toReal

attribute [instance] Places.lattice

abbrev Places.localCost (A : Places) (ℓ : Nat.Primes) (φ : ℝ) (x y : A.space) : ℝ :=
  (A.shifted ℓ φ x y).toReal

abbrev Places.defect (A : Places) (ℓ : Nat.Primes) (x y : A.space) : ℝ :=
  (A.defectIndex ℓ x y).toReal

/-- The degree inequality on unit subspaces (P.M44989:175–180),
the height inequality at q (P.M86432:92–94), and the single-place
bounds in P.M78307:33–36,53–69. -/
structure Degree (A : Places) where
  deg : A.space → ℝ
  summable : ∀ {x y}, A.regular x → A.regular y →
    Summable fun ℓ : Nat.Primes => Real.log ℓ * A.defect ℓ x y
  degree_bound : ∀ {x y}, A.regular x → A.regular y →
    deg x + deg y + (∑' ℓ : Nat.Primes, Real.log ℓ * A.defect ℓ x y) - 4 ≤ deg (x ⊔ y) + deg (x ⊓ y)
  height_bound : ∀ q {x y}, A.regular x → A.regular y → ∀ z,
    A.height q x z + A.height q y z - A.defect q x y ≤ A.height q (x ⊔ y) z + A.height q (x ⊓ y) z
  cost_sup : ∀ ℓ {φ : ℝ} {x y}, 0 ≤ φ → A.regular x → A.regular y → ∀ z,
    A.localCost ℓ φ (x ⊔ y) z ≤ A.localCost ℓ φ x z + A.localCost ℓ φ y z + A.defect ℓ x y
  cost_inf : ∀ ℓ {φ : ℝ} {x y}, 0 ≤ φ → A.regular x → A.regular y → ∀ z,
    A.localCost ℓ φ z (x ⊓ y) ≤ A.localCost ℓ φ z x + A.localCost ℓ φ z y + A.defect ℓ x y
  cost_lower : ∀ ℓ {φ : ℝ} {x y}, 0 ≤ φ → A.regular x → A.regular y →
    φ * rel x y ≤ A.localCost ℓ φ x y + A.defect ℓ x y

-- Project 11, P.M95573:58, P.M99433:24–28 and 45–50.
-- Potential and integer cost conditions from P.M12104:18–19,24–25,68–72,86–100.
def primeSupport (m : ℕ) : Finset Nat.Primes := (m.primeFactors.subtype Nat.Prime :)
def cost (A : Places) (m : ℕ) (φ : ℝ) (U U' : A.space) : ℝ :=
  ∑ ℓ ∈ primeSupport m, Real.log ℓ * A.localCost ℓ (φ * m.factorization ℓ) U U'

def totalDefect (A : Places) (U U' : A.space) : ℝ :=
  ∑' ℓ : Nat.Primes, Real.log ℓ * A.defect ℓ U U'
def CostBound : Prop := ∀ (A : Places) (m : ℕ) (φ : ℝ) (U U' : A.space), 0 ≤ φ →
  0 ≤ cost A m φ U U' ∧ cost A m φ U U' ≤ Real.log m * φ * rel U U'

def CostTriangle : Prop :=
  ∀ (A : Places) (m : ℕ) (φ : ℝ) (U U' V : A.space), 0 ≤ φ →
    cost A m φ U V ≤ cost A m φ U U' + cost A m φ U' V
section
variable {A : Places} (d : Degree A)
def potential (q : Nat.Primes) (n : A.point q) (T : A.space) : ℝ :=
  d.deg T + Real.log q * A.height q T n
end
def awayDefect (A : Places) (q : Nat.Primes) (U U' : A.space) : ℝ :=
  totalDefect A U U' - Real.log q * A.defect q U U'
def PotentialLattice : Prop :=
  ∀ (A : Places) (d : Degree A) (q : Nat.Primes) (n : A.point q)
    (S T : A.space), A.regular S → A.regular T → 0 ≤ awayDefect A q S T ∧
    potential d q n S + potential d q n T + awayDefect A q S T ≤
      potential d q n (S ⊔ T) + potential d q n (S ⊓ T) + 4
def IntegerCosts : Prop :=
  ∀ (A : Places) (_ : Degree A) (q : Nat.Primes) (U U' : A.space), A.regular U → A.regular U' →
    (∀ (m : ℕ) (φ φ' : ℝ), 0 ≤ φ → φ ≤ φ' → cost A m φ U U' ≤ cost
        A m φ' U U') ∧
    (∀ (m : ℕ) (φ : ℝ) (V : A.space), 0 ≤ φ → ¬ (q : ℕ) ∣ m → cost A m φ (U ⊔
        U') V ≤
          cost A m φ U V + cost A m φ U' V + awayDefect A q U
              U' ∧
        cost A m φ V (U ⊓ U') ≤
          cost A m φ V U + cost A m φ V U' + awayDefect A q U
              U') ∧
    ∀ (ι : Type) [Fintype ι] (m : ι → ℕ) (φ : ι → ℝ), (∀ f, 0 ≤ φ f) → (∀ f, ¬ (q : ℕ) ∣ m f) →
      Pairwise (fun f f' => Nat.Coprime (m f) (m f')) →
      ∑ f, (Real.log (m f) * φ f * ValuedLattice.rel U U' - cost A (m f) (φ f) U U') ≤
        awayDefect A q U U'

-- Project 11, P.M22911
theorem log_factorization (m : ℕ) (φ r : ℝ) :
    Real.log m * φ * r = ∑ ℓ ∈ primeSupport m, Real.log ℓ * (φ * m.factorization ℓ * r) := by
  refine Eq.trans ?_ (Finset.sum_subtype_of_mem (s := m.primeFactors) (p := Nat.Prime)
    (fun p : ℕ => Real.log p * (φ * m.factorization p * r))
    fun _ hp => Nat.prime_of_mem_primeFactors hp).symm
  rw [Real.log_nat_eq_sum_factorization, Finsupp.sum, Finset.sum_mul, Finset.sum_mul]
  exact Finset.sum_congr rfl fun p _ => by ring

theorem weighted_sum_mono {s : Finset Nat.Primes} {f f' : Nat.Primes → ℝ}
    (h : ∀ ℓ, f ℓ ≤ f' ℓ) : ∑ ℓ ∈ s, Real.log ℓ * f ℓ ≤ ∑ ℓ ∈ s, Real.log ℓ * f' ℓ :=
  Finset.sum_le_sum fun ℓ _ => mul_le_mul_of_nonneg_left (h ℓ) (Real.log_natCast_nonneg _)

theorem scaled_exponent_nonneg {m : ℕ} {φ : ℝ} (hφ : 0 ≤ φ) (ℓ : Nat.Primes) :
    0 ≤ φ * m.factorization ℓ :=
  mul_nonneg hφ (Nat.cast_nonneg _)

theorem cost_bound : CostBound := by
  intro A m φ U U' hφ
  refine ⟨Finset.sum_nonneg fun _ _ => mul_nonneg (Real.log_natCast_nonneg _) ENNReal.toReal_nonneg,
    ?_⟩
  rw [log_factorization]
  exact weighted_sum_mono fun ℓ =>
    A.scaled_le ℓ (scaled_exponent_nonneg hφ ℓ) U U'

theorem cost_triangle : CostTriangle := by
  intro A m φ U U' V hφ
  simp only [cost, ← Finset.sum_add_distrib, ← mul_add]
  exact weighted_sum_mono fun ℓ =>
    A.triangle ℓ (scaled_exponent_nonneg hφ ℓ) U U' V

-- Project 11, P.M87996
theorem sum_le_away {A : Places} (d : Degree A) (q : Nat.Primes)
    {U U' : A.space} (hU : A.regular U) (hU' : A.regular U') {s : Finset Nat.Primes} (hs : q ∉ s) :
    ∑ ℓ ∈ s, Real.log ℓ * A.defect ℓ U U' ≤ awayDefect A q U U' := by
  have h : ∑ ℓ ∈ insert q s, Real.log ℓ * A.defect ℓ U U' ≤ totalDefect A U U' :=
    (d.summable hU hU').sum_le_tsum _ fun ℓ _ =>
      mul_nonneg (Real.log_natCast_nonneg _) ENNReal.toReal_nonneg
  rw [Finset.sum_insert hs] at h
  unfold awayDefect
  linarith

theorem notMem_support {q : Nat.Primes} {m : ℕ} (h : ¬ (q : ℕ) ∣ m) : q ∉ primeSupport m :=
  fun hq => h (Nat.dvd_of_mem_primeFactors (Finset.mem_subtype.1 hq))

theorem cost_error_le_sum {A : Places} (d : Degree A) {m : ℕ} {φ : ℝ} (hφ : 0 ≤ φ)
    {U U' : A.space} (hU : A.regular U) (hU' : A.regular U') :
    Real.log m * φ * ValuedLattice.rel U U' - cost A m φ U U' ≤
      ∑ ℓ ∈ primeSupport m, Real.log ℓ * A.defect ℓ U U' := by
  rw [sub_le_iff_le_add', log_factorization]
  simp only [cost, ← Finset.sum_add_distrib, ← mul_add]
  exact weighted_sum_mono fun ℓ =>
    d.cost_lower ℓ (scaled_exponent_nonneg (m := m) hφ ℓ) hU hU'

theorem potential_lattice : PotentialLattice := by
  intro A d q n S T hS hT
  refine ⟨by simpa using sum_le_away d q hS hT (Finset.notMem_empty q), ?_⟩
  have degree_bound := d.degree_bound hS hT
  -- Adding the height inequality cancels exactly the q term.
  have hb := mul_le_mul_of_nonneg_left (d.height_bound q hS hT n) (Real.log_natCast_nonneg q)
  unfold potential awayDefect totalDefect
  linarith

theorem integer_costs : IntegerCosts := by
  intro A d q U U' hU hU'
  refine ⟨fun m φ φ' hφ hle => ?_, fun m φ V hφ hq => ?_, fun ι _ m φ hφ hq hcop => ?_⟩
  · exact weighted_sum_mono fun ℓ =>
      have nonnegative := scaled_exponent_nonneg (m := m) hφ ℓ
      have hle' : φ * m.factorization ℓ ≤ φ' * m.factorization ℓ := mul_le_mul_of_nonneg_right hle (Nat.cast_nonneg _)
      A.mono ℓ nonnegative hle' U U'
  · have hs := sum_le_away d q hU hU' (notMem_support hq)
    have nonnegative := scaled_exponent_nonneg (m := m) hφ
    have hsup : cost A m φ (U ⊔ U') V ≤ cost A m φ U V +
        cost A m φ U' V +
        ∑ ℓ ∈ primeSupport m, Real.log ℓ * A.defect ℓ U U' := by
      simp only [cost, ← Finset.sum_add_distrib, ← mul_add]
      exact weighted_sum_mono
          fun ℓ => d.cost_sup ℓ (nonnegative ℓ) hU hU' V
    have hinf : cost A m φ V (U ⊓ U') ≤ cost A m φ V U +
        cost A m φ V U' +
        ∑ ℓ ∈ primeSupport m, Real.log ℓ * A.defect ℓ U U' := by
      simp only [cost, ← Finset.sum_add_distrib, ← mul_add]
      exact weighted_sum_mono
          fun ℓ => d.cost_inf ℓ (nonnegative ℓ) hU hU' V
    exact ⟨by linarith, by linarith⟩
  · classical
    -- Coprimality ensures that each local defect appears at most once.
    have disjoint : Set.PairwiseDisjoint (Finset.univ : Finset ι) fun f => primeSupport (m f) :=
      fun f _ f' _ ne => Finset.disjoint_left.2 fun ℓ hℓ hprime =>
        Finset.disjoint_left.1 (hcop ne).disjoint_primeFactors (Finset.mem_subtype.1 hℓ)
          (Finset.mem_subtype.1 hprime)
    have hq' : q ∉ Finset.univ.biUnion fun f => primeSupport (m f) := by
      simpa using fun f => notMem_support (hq f)
    refine (Finset.sum_le_sum fun f _ => cost_error_le_sum d (hφ f) hU hU').trans ?_
    rw [← Finset.sum_biUnion disjoint]
    exact sum_le_away d q hU hU' hq'

end PrimeCosts

end RationalAbcReading.LocalGeometry
