import RationalAbc.LocalEstimate.ResidueFamily
import RationalAbc.ExchangeWeights
import RationalAbc.Lifts.ShiftedBoxEstimate

/-!
# From a pair of residues to a Gaussian grid

A pair of labels (β, false), (β, true) supplies the two coordinates at β.
A twist adds z times the second residue to the first. The two weights
land at digit j β, so the corresponding selector has level j β + 1.
Level zero always means the zero weight.

GaussianData records the interface needed for the threshold extension.
The upstream development first constructs Gaussian blocks and then
their cell model. Here the model, its compatibility with the twisted
filtration and two identities about the shifted step are explicit inputs.
This file gives no existence result for these data.
-/

noncomputable section
open MeasureTheory ProbabilityTheory RationalAbcReading.Lifts
open scoped NNReal BigOperators
namespace RationalAbcReading.LocalGeometry
namespace LinearSystems.ResidueGeometry
open LinearSystems.Sampling MetricCone
variable {p : ℕ} [Fact p.Prime] [NeZero p]

-- Project 11 · P.M46990 · lines 37–45
-- Projected comparison. The selectors use four laws. The other nine and the parameters κ₁ and l are omitted.
structure LinearLaws {W : Sampling.PrimeModel p} {n : ℕ} (ζ : ResidueFamily W n) (κ : ℝ) : Prop where
  add : ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (E : σ → Sample → ZMod (p ^ n)) a b,
    UniformSample (fun ω α => E α ω) → ζ E (a + b) = ζ E a ⊞₂ ζ E b
  smul : ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (E : σ → Sample → ZMod (p ^ n)) (t : ℝ≥0) a,
    UniformSample (fun ω α => E α ω) → ζ E (t • a) = t • ζ E a
  gram : ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (E : σ → Sample → ZMod (p ^ n)) a b, UniformSample (fun ω α => E α ω) →
    MetricCone.coneInner (ζ E a) (ζ E b) = ∑ x, ∑ y, (a x : ℝ) * RationalAbcReading.Preliminary.Exchange.gramKernel σ n κ x y * b y
  sub : ∀ {σ τ : Type} [Fintype σ] [DecidableEq σ] [Fintype τ] (E : σ → Sample → ZMod (p ^ n)) (i : τ ↪ σ) a,
    UniformSample (fun ω α => E α ω) → (∀ q, q.1 ∉ Set.range i → a q = 0) → ζ E a = ζ (E ∘ i) fun q => a (i q.1, q.2)

end LinearSystems.ResidueGeometry

-- Project 11 · P.M43550
-- The selector argument needs only the four displayed clauses.
open scoped NNReal BigOperators
namespace LinearSystems.Coordinates.GaussianGrid.Selectors
open MetricCone LinearSystems.Sampling
variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : PrimeModel p} {n : ℕ} {ζ : ResidueGeometry.ResidueFamily W n} {κ : ℝ}
  {τ : Type} [Fintype τ] [DecidableEq τ] {E : τ → Sample → ZMod (p ^ n)}

def levelSelector (n : ℕ) (α : τ) (i : ℕ) : τ × Fin n → ℝ≥0 := fun q => if q.1 = α ∧ (q.2 : ℕ) + 1 = i then 1 else 0

omit [Fintype τ] in
theorem levelSelector_zero (α : τ) : levelSelector n α 0 = 0 := funext fun q => by simp [levelSelector]

omit [Fintype τ] in
theorem levelSelector_succ (α : τ) (i : Fin n) : levelSelector n α (i + 1) = Pi.single (α, i) 1 := funext fun q => by
  simp [levelSelector, Pi.single_apply, Prod.ext_iff, Fin.ext_iff]

variable (h : ResidueGeometry.LinearLaws ζ κ) (hE : UniformSample fun ω α => E α ω)
include h hE

theorem apply_zero : ζ E 0 = 0 := by simpa using h.smul E 0 0 hE

theorem apply_sum {J : Type} (s : Finset J) (a : J → τ × Fin n → ℝ≥0) :
    ζ E (∑ k ∈ s, a k) = ShiftedBoxEstimate.coneSum s fun k => ζ E (a k) := by
  rw [ShiftedBoxEstimate.coneSum, ← Finset.sum_map_toList]
  induction s.toList with
  | nil => exact apply_zero h hE
  | cons k l ih => rw [List.map_cons, List.sum_cons, h.add E _ _ hE, ih, List.map_cons, List.foldr_cons]

theorem apply_levelSelector_succ (α : τ) (i : Fin n) : ζ E (levelSelector n α (i + 1)) = ζ (fun _ : Unit => E α) (Pi.single ((), i) 1) := by
  refine (h.sub E ⟨fun _ : Unit => α, fun _ _ _ => rfl⟩ (levelSelector n α (i + 1)) hE
    fun q hq => ite_eq_right fun e => hq ⟨(), e.1.symm⟩).trans (congrArg _ (funext fun q => ?_))
  change levelSelector n α (i + 1) (α, q.2) = _
  simp [levelSelector, Pi.single_apply, Prod.ext_iff, Fin.ext_iff]

theorem coneInner_apply_add (a b c : τ × Fin n → ℝ≥0) : coneInner (ζ E a) (ζ E (b + c)) = coneInner (ζ E a) (ζ E b) + coneInner (ζ E a) (ζ E c) := by
  simp only [h.gram E _ _ hE, Pi.add_apply, NNReal.coe_add, mul_add, Finset.sum_add_distrib]

theorem coneInner_levelSelector (α γ : τ) {i k : ℕ} (hi : i ≤ n) (hk : k ≤ n) :
    coneInner (ζ E (levelSelector n α i)) (ζ E (levelSelector n γ k)) = if α = γ then (min i k : ℕ) * κ else 0 := by
  rcases i with _ | i
  · simp [levelSelector_zero, apply_zero h hE]
  rcases k with _ | k
  · simp [levelSelector_zero, apply_zero h hE]
  rw [levelSelector_succ α ⟨i, hi⟩, levelSelector_succ γ ⟨k, hk⟩, h.gram E _ _ hE,
    Finset.sum_eq_single_of_mem (α, ⟨i, hi⟩) (Finset.mem_univ _) fun x _ hx => by simp [hx],
    Finset.sum_eq_single_of_mem (γ, ⟨k, hk⟩) (Finset.mem_univ _) fun x _ hx => by simp [hx]]
  simp [RationalAbcReading.Preliminary.Exchange.gramKernel, min_add_add_right]

end LinearSystems.Coordinates.GaussianGrid.Selectors

namespace LinearSystems.Coordinates
open MetricCone Sampling

-- Project 11 · P.M30832 · line 50
def CenteredGaussian {L : Type} [CompleteValuedLattice L] (y : LatticeFiltration L) : Prop := y.distribution = gaussianReal 0 (coneNorm y ^ 2).toNNReal

namespace GaussianGrid
open Selectors
variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : PrimeModel p} {n : ℕ}
  {σ : Type} [Fintype σ] [DecidableEq σ]

-- Project 11 · P.M73559 · lines 21–27
def twistResidues (z : σ → ℤ) (E : σ × Bool → Sample → ZMod (p ^ n)) : σ × Bool → Sample → ZMod (p ^ n)
  | (β, false) => E (β, false) + (z β : ZMod (p ^ n)) • E (β, true)
  | (β, true) => E (β, true)
def pairedWeights (n : ℕ) (j : σ → ℕ) (s t : σ → ℝ≥0) : (σ × Bool) × Fin n → ℝ≥0 := fun q =>
  if (q.2 : ℕ) = j q.1.1 then (if q.1.2 then t q.1.1 else s q.1.1) else 0
def twistedFiltration (ζ : ResidueGeometry.ResidueFamily W n) (j : σ → ℕ) (E : σ × Bool → Sample → ZMod (p ^ n)) (z : σ → ℤ) (s t : σ → ℝ≥0) : W.M.UnitFiltration :=
  ζ (twistResidues z E) (pairedWeights n j s t)

/-- The two levels that enter the shift. In P.M16955:104 the
source uses the image of the box sum on the β block. Mapping a box sum
and applying the two level identities in P.M86419:23–36 gives this
formula, including the zero level when j β = 0. -/
def shiftFiltration (ζ : ResidueGeometry.ResidueFamily W n) (j : σ → ℕ)
    (E : σ × Bool → Sample → ZMod (p ^ n)) (β : σ) : W.M.UnitFiltration :=
  ζ E (levelSelector n (β, false) (j β)) ⊞₂ ζ E (levelSelector n (β, true) 1)

/-- Data used from P.M73559 and P.M16955, after passing to the ambient
valued space. The projection Y_eq exposes the formula from P.M16955:218.
The two final fields record P.M16955:107 and :121. The first coordinate
at level j β + 1 is represented by its selector, and the shifted one
by the twist with z β = p ^ j β (P.M73559:162–166). -/
structure GaussianData (ζ : ResidueGeometry.ResidueFamily W n) (κ : ℝ) (j : σ → ℕ)
    (E : σ × Bool → Sample → ZMod (p ^ n)) where
  pos : 0 < κ
  lt : ∀ β, j β < n
  uniform : UniformSample fun ω α => E α ω
  linear : ResidueGeometry.LinearLaws ζ κ
  normal : ∀ a, CenteredGaussian (ζ E a)
  gaussianModel : GaussianModel p W.M j κ
  Y_eq : ∀ z s t c, gaussianModel.Y z s t c = (twistedFiltration ζ j E z s t).step c
  shift_sum : ∀ β, ζ E (levelSelector n (β, false) (j β + 1)) ⊞₂
      twistedFiltration ζ j E (Pi.single β (p ^ j β)) (Pi.single β 1) 0 =
    shiftFiltration ζ j E β ⊞₂ ζ E (levelSelector n (β, false) (j β + 1))
  shift_respects : ∀ β a, gaussianModel.C.RespectsCells ((shiftFiltration ζ j E β).step a)

end GaussianGrid
end LinearSystems.Coordinates
end RationalAbcReading.LocalGeometry
