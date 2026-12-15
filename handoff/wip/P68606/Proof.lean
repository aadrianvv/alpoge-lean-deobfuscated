module

public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.FieldTheory.Separable
public import Mathlib.FieldTheory.SplittingField.Construction
public import Mathlib.RingTheory.Localization.FractionRing
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Polynomial.Basic
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
Project 02 · P.M68606:13–85 (adapted).

The octic logarithmic derivative factors. This proves squarefreeness
over the rationals and excludes degenerate nodes over any integral
domain, with the characteristic-two calculation treated separately.
-/

set_option autoImplicit false

namespace NodalOcticTeaching

open Polynomial

-- project-02 · P.M68606 · line 13 · H
noncomputable def cyclotomicQuartic (R : Type) [CommRing R] : R[X] := X ^ 4 + X ^ 3 + X ^ 2 + X + 1

-- project-02 · P.M68606 · lines 15–17 · w167655 · adapted
theorem octicExpansion (R : Type) [CommRing R] : cyclotomicQuartic R ^ 2 + 4 * X ^ 4 =
    X ^ 8 + 2 * X ^ 7 + 3 * X ^ 6 + 4 * X ^ 5 + 9 * X ^ 4 + 4 * X ^ 3 + 3 * X ^ 2 + 2 * X + 1 := by
  simp only [cyclotomicQuartic]
  ring

-- project-02 · P.M68606 · lines 19–22 · w734984 · adapted
theorem octicMonicAndDegree (R : Type) [CommRing R] [Nontrivial R] :
    (cyclotomicQuartic R ^ 2 + 4 * X ^ 4).Monic ∧
      (cyclotomicQuartic R ^ 2 + 4 * X ^ 4).natDegree = 8 := by
  rw [octicExpansion]
  constructor
  · monicity!
  · compute_degree!

section Values

variable {K : Type*} [CommRing K]

private def H (x : K) : K := x ^ 4 + x ^ 3 + x ^ 2 + x + 1
private def H₁ (x : K) : K := 4 * x ^ 3 + 3 * x ^ 2 + 2 * x + 1
private def H₂ (x : K) : K := 12 * x ^ 2 + 6 * x + 2
private def D (x : K) : K := 2 * x ^ 2 + x + 2
private def B (x : K) : K := (x ^ 2 - 1) * D x
private def B₁ (x : K) : K := 2 * x * D x + (x ^ 2 - 1) * (4 * x + 1)
private def F (x : K) : K := H x ^ 2 + 4 * x ^ 4
private def F₁ (x : K) : K := 2 * H x * H₁ x + 4 * (4 * x ^ 3)
private def F₂ (x : K) : K := 2 * H₁ x ^ 2 + 2 * H x * H₂ x + 4 * (12 * x ^ 2)

-- project-02 · P.M68606 · lines 24–37, 62–75 · structural replacements for the certificates
private theorem factoredDerivative (x : K) : x * F₁ x - 4 * F x = 2 * H x * B x := by
  unfold F₁ F H H₁ B D
  ring

private theorem factoredSecondDerivative (x : K) : x * F₂ x - 3 * F₁ x =
    2 * H₁ x * B x + 2 * H x * B₁ x := by
  unfold F₂ F₁ H H₁ H₂ B B₁ D
  ring

private theorem squareIdentity (x : K) :
    16 * F x = 89 * x ^ 4 + D x ^ 2 * (D x ^ 2 - 10 * x ^ 2) := by
  unfold F H D
  ring

end Values

section PolynomialValues

variable {R K : Type} [CommRing R] [CommRing K] [Algebra R K]

private theorem hFirst : (cyclotomicQuartic R).derivative = 4 * X ^ 3 + 3 * X ^ 2 + 2 * X + 1 := by
  simp only [cyclotomicQuartic, derivative_add, derivative_X_pow, derivative_X, derivative_one, map_natCast]
  push_cast
  ring

private theorem hSecond : (cyclotomicQuartic R).derivative.derivative = 12 * X ^ 2 + 6 * X + 2 := by
  simp only [hFirst (R := R), derivative_add, derivative_mul, derivative_X_pow, derivative_X,
    derivative_one, derivative_ofNat, map_natCast]
  push_cast
  ring

private theorem quarticValues (x : K) :
    aeval x (cyclotomicQuartic R) = H x ∧ aeval x (cyclotomicQuartic R).derivative = H₁ x ∧
      aeval x (cyclotomicQuartic R).derivative.derivative = H₂ x := by
  rw [hSecond, hFirst]
  simp [cyclotomicQuartic, H, H₁, H₂]

private theorem monomialValues (x : K) :
    aeval x (X ^ 4 : R[X]) = x ^ 4 ∧ aeval x (X ^ 4 : R[X]).derivative = 4 * x ^ 3 ∧
      aeval x (X ^ 4 : R[X]).derivative.derivative = 12 * x ^ 2 := by
  have first : (X ^ 4 : R[X]).derivative = 4 * X ^ 3 := by
    simp only [derivative_X_pow, map_natCast]
    push_cast
    ring
  have second : (X ^ 4 : R[X]).derivative.derivative = 12 * X ^ 2 := by
    simp only [first, derivative_mul, derivative_ofNat, derivative_X_pow, map_natCast]
    push_cast
    ring
  rw [second, first]
  simp

private theorem octicValues (x : K) :
    aeval x (cyclotomicQuartic R ^ 2 + 4 * X ^ 4) = F x ∧
      aeval x (cyclotomicQuartic R ^ 2 + 4 * X ^ 4).derivative = F₁ x := by
  obtain ⟨a, a₁, _⟩ := quarticValues (R := R) x
  obtain ⟨b, b₁, _⟩ := monomialValues (R := R) x
  constructor
  · simp only [F, map_add, map_mul, map_pow, map_ofNat, a, aeval_X]
  · have der : (cyclotomicQuartic R ^ 2 + 4 * X ^ 4).derivative =
          2 * cyclotomicQuartic R * (cyclotomicQuartic R).derivative + 4 * (X ^ 4 : R[X]).derivative := by
      simp only [derivative_add, derivative_mul, derivative_pow, derivative_ofNat, zero_mul,
        zero_add, map_natCast]
      push_cast
      ring
    simp only [der, map_add, map_mul, map_ofNat, a, a₁, b₁, F₁]

end PolynomialValues

section Domains

variable {K : Type*} [CommRing K] [IsDomain K]

private theorem repeatedRoot (x : K) (two : (2 : K) ≠ 0) (root : F x = 0) (slope : F₁ x = 0) :
    x ≠ 0 ∧ H x ≠ 0 ∧ B x = 0 := by
  have xNonzero : x ≠ 0 := by
    intro xZero
    simp [F, H, xZero] at root
  have hNonzero : H x ≠ 0 := by
    intro hZero
    have fourNonzero : (4 : K) ≠ 0 := by
      have twice := mul_ne_zero two two
      norm_num at twice
      exact twice
    have vanishes : (4 : K) * x ^ 4 = 0 := by simpa [F, hZero] using root
    exact (mul_ne_zero fourNonzero (pow_ne_zero _ xNonzero)) vanishes
  have factored := factoredDerivative x
  rw [root, slope, mul_zero, mul_zero, sub_zero] at factored
  exact ⟨xNonzero, hNonzero, (mul_eq_zero.mp factored.symm).resolve_left (mul_ne_zero two hNonzero)⟩

private theorem rootAndDZeroForceEightyNine (x : K) (xNonzero : x ≠ 0) (root : F x = 0)
    (dZero : D x = 0) : (89 : K) = 0 := by
  have identity := squareIdentity x
  have vanishes : (89 : K) * x ^ 4 = 0 := by simpa [root, dZero, eq_comm] using identity
  exact (mul_eq_zero.mp vanishes).resolve_right (pow_ne_zero _ xNonzero)

private theorem cannotBeTripleRoot (x : K) (two : (2 : K) ≠ 0)
    (root : F x = 0) (slope : F₁ x = 0) (curvature : F₂ x = 0) : False := by
  obtain ⟨xNonzero, hNonzero, bZero⟩ := repeatedRoot x two root slope
  have second := factoredSecondDerivative x
  simp [slope, curvature, bZero] at second
  have bFirstZero : B₁ x = 0 :=
    (mul_eq_zero.mp second.symm).resolve_left (mul_ne_zero two hNonzero)
  by_cases dZero : D x = 0
  · have eightyNine := rootAndDZeroForceEightyNine x xNonzero root dZero
    have vanishes : (x ^ 2 - 1) * (4 * x + 1) = 0 := by simpa [B₁, dZero] using bFirstZero
    have fifteen : (15 : K) = 0 := by
      rcases mul_eq_zero.mp vanishes with ax | dFirst
      · have xPlusFour : x + 4 = 0 := by
          unfold D at dZero
          linear_combination dZero - 2 * ax
        linear_combination (4 - x) * xPlusFour + ax
      · unfold D at dZero
        linear_combination 8 * dZero - (4 * x + 1) * dFirst
    apply one_ne_zero (α := K)
    linear_combination 6 * fifteen - eightyNine
  · have ax : x ^ 2 - 1 = 0 := (mul_eq_zero.mp bZero).resolve_right dZero
    have vanishes : 2 * x * D x = 0 := by simpa [B₁, ax] using bFirstZero
    exact (mul_ne_zero (mul_ne_zero two xNonzero) dZero) vanishes

end Domains

-- project-02 · P.M68606 · lines 24–37 · w064614 · adapted
theorem octicSquarefreeOverRationals : Squarefree (cyclotomicQuartic ℚ ^ 2 + 4 * X ^ 4) := by
  apply Separable.squarefree
  apply (Polynomial.isCoprime_iff_aeval_ne_zero _ _).mpr
  intro K _ _ _ x
  let _ : CharZero K := algebraRat.charZero K
  by_cases vanishes : aeval x (cyclotomicQuartic ℚ ^ 2 + 4 * X ^ 4) = 0
  · right
    intro derivativeVanishes
    obtain ⟨oct, derivative⟩ := octicValues (R := ℚ) x
    have root : F x = 0 := oct ▸ vanishes
    have slope : F₁ x = 0 := derivative ▸ derivativeVanishes
    obtain ⟨xNonzero, _, bZero⟩ := repeatedRoot x two_ne_zero root slope
    rcases mul_eq_zero.mp bZero with ax | dZero
    · have fx : (x - 1) * (x + 1) = 0 := by linear_combination ax
      rcases mul_eq_zero.mp fx with plus | minus
      · have h := sub_eq_zero.mp plus
        norm_num [h, F, H] at root
      · have h : x = -1 := eq_neg_iff_add_eq_zero.mpr minus
        norm_num [h, F, H] at root
    · exact (by norm_num : (89 : K) ≠ 0) (rootAndDZeroForceEightyNine x xNonzero root dZero)
  · exact Or.inl vanishes

-- project-02 · P.M26720 · HasNondegenerateNodes · unchanged specification
def HasNondegenerateNodes {R : Type} [CommRing R] (h f : R[X]) : Prop :=
  ∀ (k : Type) [CommRing k] [IsDomain k] [Algebra R k] (x v : k),
    v ^ 2 + aeval x h * v = aeval x f → 2 * v + aeval x h = 0 →
    aeval x h.derivative * v = aeval x f.derivative →
    aeval x h.derivative ^ 2 - 2 * (aeval x h.derivative.derivative * v - aeval x f.derivative.derivative) ≠ 0

-- project-02 · P.M68606 · lines 39–75 · w494919 · adapted
/-- The same factorization excludes degenerate nodes away from characteristic two. -/
theorem cyclotomicPairHasNondegenerateNodes (R : Type) [CommRing R] :
    HasNondegenerateNodes (cyclotomicQuartic R) (X ^ 4) := by
  intro K _ _ _ x v curve vertical horizontal
  obtain ⟨a, a₁, a₂⟩ := quarticValues (R := R) x
  obtain ⟨b, b₁, b₂⟩ := monomialValues (R := R) x
  rw [a, b] at curve
  rw [a] at vertical
  rw [a₁, b₁] at horizontal
  intro degenerate
  rw [a₁, a₂, b₂] at degenerate
  by_cases twoZero : (2 : K) = 0
  · have hZero : H x = 0 := by linear_combination vertical - v * twoZero
    have hPrimeSqZero : H₁ x ^ 2 = 0 := by
      linear_combination degenerate + (H₂ x * v - 12 * x ^ 2) * twoZero
    have hPrimeZero : H₁ x = 0 := (pow_eq_zero_iff two_ne_zero).mp hPrimeSqZero
    have xSq : x ^ 2 = 1 := by
      unfold H₁ at hPrimeZero
      linear_combination hPrimeZero - (2 * x ^ 3 + x ^ 2 + x + 1) * twoZero
    have hOne : H x = 1 := by
      unfold H
      linear_combination (x ^ 2 + x + 2) * xSq + (x + 1) * twoZero
    exact one_ne_zero (hOne.symm.trans hZero)
  · have root : F x = 0 := by
      unfold F
      linear_combination (2 * v + H x) * vertical - 4 * curve
    have slope : F₁ x = 0 := by
      unfold F₁
      linear_combination 2 * H₁ x * vertical - 4 * horizontal
    have curvature : F₂ x = 0 := by
      unfold F₂
      linear_combination 2 * degenerate + 2 * H₂ x * vertical
    exact cannotBeTripleRoot x twoZero root slope curvature

-- project-02 · P.M68606 · lines 77–85 · w246306 · adapted
/-- A square divisor that becomes a unit over the fraction field is constant; monicity makes it a unit already. -/
theorem monicSquarefreeOfFractionField {R K : Type} [CommRing R] [IsDomain R] [Field K]
    [Algebra R K] [IsFractionRing R K] {p : R[X]} (monic : p.Monic)
    (overField : Squarefree (p.map (algebraMap R K))) : Squarefree p := by
  intro g repeatedDivisor
  have mappedDivisor : g.map (algebraMap R K) * g.map (algebraMap R K) ∣ p.map (algebraMap R K) := by
    rw [← Polynomial.map_mul]
    exact Polynomial.map_dvd _ repeatedDivisor
  have degreeZero := natDegree_eq_zero_of_isUnit (overField (g.map (algebraMap R K)) mappedDivisor)
  rw [natDegree_map_eq_of_injective (IsFractionRing.injective R K)] at degreeZero
  have leadingUnit := monic.isUnit_leadingCoeff_of_dvd ((dvd_mul_right g g).trans repeatedDivisor)
  rw [eq_C_of_natDegree_eq_zero degreeZero]
  exact isUnit_C.mpr (by simpa [leadingCoeff, degreeZero] using leadingUnit)

end NodalOcticTeaching
