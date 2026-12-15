import Notes.CubicDiscriminantBound.StatementData
import Mathlib.Data.Nat.Factorial.Basic

/-!
The shared data for the residue-class index comparison. The formulas and
arithmetic hypotheses are the published ones; only short definition
passages are needed. The height and generator-discriminant predicate use
the same statement data as the cubic discriminant example.
-/

noncomputable section

namespace SkolemClassIndexCutoffData

open NumberField Polynomial
open CubicDiscriminantTeaching (generatorAbsoluteLogHeight)

section ExponentialBound

variable {K : Type} [Field K] [NumberField K] {n : ℕ}

-- Project 03 · P.M44426 · lines 86–96, 99
def exponentialPolynomialHeight (e : ℕ) (α : Fin n → K) (P : Fin n → Polynomial K) : ℝ :=
  generatorAbsoluteLogHeight α + ∑ i, generatorAbsoluteLogHeight (fun j : Fin (e + 1) => (P i).coeff j)

def hasNondegenerateBases (α : Fin n → K) : Prop :=
  (∀ i, α i ≠ 0) ∧ ∀ i j, i ≠ j → ∀ m : ℕ, 0 < m → (α i / α j) ^ m ≠ 1

def exponentialPolynomialZeroBound (n e d A : ℕ) : Prop :=
  ∀ (K : Type) [Field K] [NumberField K], Module.finrank ℚ K = d → ∀ (α : Fin n → K) (P : Fin n → Polynomial K),
    hasNondegenerateBases α → (∀ i, (P i).natDegree ≤ e) → ∀ k : ℤ,
      ∑ i, (P i).eval (k : K) * α i ^ k = 0 → (∃ i, (P i).eval (k : K) ≠ 0) →
      (|k| : ℝ) ≤ A * (1 + exponentialPolynomialHeight e α P + Real.log |(discr K : ℝ)|)

def ExponentialPolynomialZeroBounds (A : ℕ → ℕ → ℕ → ℕ) : Prop := ∀ n e d : ℕ, exponentialPolynomialZeroBound n e d (A n e d)

end ExponentialBound

-- Project 03 · P.M37901 · line 68
def torsionBound2 (d : ℕ) : ℕ := (2 * d) ^ (d + 1)

-- Project 03 · P.M40951 · lines 17–21
def exponentialPolynomialValue {F : Type*} [Field F] {n : ℕ} (α : Fin n → F) (P : Fin n → F[X]) (k : ℕ) : F :=
  ∑ i, (P i).eval (k : F) * α i ^ k

def IsIntegralWithHouseBound {K : Type*} [Field K] (R : ℝ) (x : K) : Prop :=
  IsIntegral ℤ x ∧ ∀ σ : K →+* ℂ, ‖σ x‖ ≤ R

-- Project 03 · P.M40951 · lines 26–43
def skolemResiduePeriod (N : ℕ) : ℕ := (torsionBound2 N.factorial).factorial

def polyCoeffBound (N M : ℕ) : ℕ := N.factorial * (N ^ N * (M + 1) ^ N) ^ N

def zeroSetConst (N M L R : ℕ) : ℕ := N ^ 2 * (M + 1) ^ L * (2 * L) ^ N * R

def zeroThreshold (N M : ℕ) : ℕ :=
  zeroSetConst N M (skolemResiduePeriod N) (polyCoeffBound N M)

def sumConstA (A : ℕ → ℕ → ℕ → ℕ) (N : ℕ) : ℕ :=
  ∑ n ∈ Finset.range (N + 1), ∑ d ∈ Finset.range (N.factorial + 1), A n N d

def sumConstC (C : ℕ → ℕ → ℕ) (N : ℕ) : ℕ :=
  ∑ n ∈ Finset.range (N + 1), ∑ d ∈ Finset.range (N.factorial + 1), C n d

def levelBound (A : ℕ → ℕ → ℕ → ℕ) (C : ℕ → ℕ → ℕ) (N M : ℕ) : ℕ :=
  sumConstA A N * (1 + skolemResiduePeriod N * (M + 1) + N * zeroThreshold N M +
    sumConstC C N * (M + 2)) + zeroThreshold N M + 1

-- Project 03 · P.M75280 · lines 77–79
def FormHeightLeLogHouseSpec : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (n : ℕ) (R : ℝ) (x : Fin n → K), 1 ≤ R →
    (∀ j, IsIntegralWithHouseBound R (x j)) → generatorAbsoluteLogHeight x ≤ Real.log R

end SkolemClassIndexCutoffData
