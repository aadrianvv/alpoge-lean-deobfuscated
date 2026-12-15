module

public import P.Consequences.P.PowerfulValuesAndPolynomialRigidity
import P.Consequences.M.MonicSeparabilityAndDiscriminant
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
Project 05, P.M94862, lines 11–59. The primitive-powerful obstruction
passes to monic polynomials. Applied to the quadratic interpolating a
sequence with second difference two, it forces the discriminant to vanish.
Keeping the square constant term visible recovers the shift by factorization.
-/

@[expose] public section

namespace ConsecutiveSquareRigidityTeaching

open Polynomial ArithmeticResults ArithmeticResults.HomogeneousMap

/-- P.M94862:11–12, `w966997`. Any prime dividing a square divides its base. -/
private theorem powerfulSquare (n : ℤ) : IsPowerful (n ^ 2) := by
  intro p prime dividesSquare
  have dividesBase : (p : ℤ) ∣ n :=
    (Nat.prime_iff_prime_int.mp prime).dvd_of_dvd_pow dividesSquare
  exact pow_dvd_pow_of_dvd dividesBase 2

/-- P.M94862:14–23, `w747545`. The two initial squares and the common second
difference determine all terms on the permitted prefix. -/
private theorem squaresFollowQuadratic (x : ℕ → ℤ) (M : ℕ)
    (secondDifference : ∀ i : ℕ, i + 2 < M →
      x (i + 2) ^ 2 - 2 * x (i + 1) ^ 2 + x i ^ 2 = 2) :
    ∀ i < M, x i ^ 2 = (i : ℤ) ^ 2 + (x 1 ^ 2 - x 0 ^ 2 - 1) * i + x 0 ^ 2 := by
  let model (i : ℕ) : ℤ := (i : ℤ) ^ 2 + (x 1 ^ 2 - x 0 ^ 2 - 1) * i + x 0 ^ 2
  have modelSecondDifference (i : ℕ) : model (i + 2) - 2 * model (i + 1) + model i = 2 := by
    dsimp [model]
    ring
  change ∀ i < M, x i ^ 2 = model i
  intro i
  induction i using Nat.twoStepInduction with
  | zero =>
    intro _
    dsimp [model]
    ring
  | one =>
    intro _
    dsimp [model]
    ring
  | more i atI atNext =>
    intro inside
    have oldTerm := atI (by omega)
    have nextTerm := atNext (by omega)
    linear_combination secondDifference i inside - modelSecondDifference i + 2 * nextTerm - oldTerm

/-- P.M94862:25–30, `w728012`. Global powerfulness implies powerfulness
away from the exceptional integer, so we may use the primitive bound with multiplier one. -/
private theorem monicPowerfulBoundOfPrimitive {G : ℕ → ℕ}
    (primitiveObstruction : PrimitivePowerfulValueObstruction G) :
    MonicPowerfulValueObstruction G := by
  intro r positiveDegree f monic degreeEq separable powerfulValues
  have degreePositive : 1 ≤ f.natDegree := degreeEq ▸ positiveDegree
  have discrNonzero := (monic_separable_iff_discr_ne_zero f monic).mp separable
  apply primitiveObstruction r f 1 monic.isPrimitive degreePositive degreeEq.le discrNonzero
    one_ne_zero (one_dvd _)
  intro i inside
  right
  intro p prime dividesValue _
  exact powerfulValues i inside p prime dividesValue

/-- P.M94862:32–55, `w737227`. The discriminant-zero quadratic is a square
with shift either the first entry or its negative. -/
private theorem squareRigidityFromPowerfulBound {G : ℕ → ℕ}
    (monicObstruction : MonicPowerfulValueObstruction G) :
    EventualConsecutiveSquares (G 2) := by
  intro M threshold x secondDifference
  let slope := x 1 ^ 2 - x 0 ^ 2 - 1
  let quadratic : ℤ[X] := X ^ 2 + C slope * X + C (x 0 ^ 2)
  have sequenceModel := squaresFollowQuadratic x M secondDifference
  have degreeTwo : quadratic.degree = 2 := by
    dsimp [quadratic]
    compute_degree!
  have quadraticMonic : quadratic.Monic := by
    dsimp [quadratic]
    monicity!
  have evaluation (i : ℕ) (inside : i < M) : quadratic.eval (i : ℤ) = x i ^ 2 := by
    simpa only [quadratic, slope, eval_add, eval_pow, eval_X, eval_mul, eval_C] using
      (sequenceModel i inside).symm

  -- A nonzero discriminant would give a separable quadratic with a full
  -- prefix of powerful values, since all its values on the prefix are squares.
  have discrZero : quadratic.discr = 0 := by
    by_contra discrNonzero
    have separable := (monic_separable_iff_discr_ne_zero quadratic quadraticMonic).mpr discrNonzero
    apply monicObstruction 2 one_le_two quadratic quadraticMonic
      (natDegree_eq_of_degree_eq_some degreeTwo) separable
    intro i inside
    rw [evaluation i (inside.trans_le threshold)]
    exact powerfulSquare _

  have slopeSquared : slope ^ 2 - 4 * x 0 ^ 2 = 0 := by
    rw [discr_of_degree_eq_two degreeTwo] at discrZero
    dsimp only [quadratic] at discrZero
    simp only [coeff_add, coeff_X_pow, coeff_C_mul, coeff_X, coeff_C] at discrZero
    norm_num at discrZero
    exact discrZero
  -- The constant coefficient was already the square of x 0, so no parity
  -- argument or division by four is needed to recover an integral shift.
  have factored : (slope - 2 * x 0) * (slope + 2 * x 0) = 0 := by
    linear_combination slopeSquared
  have shiftExists : ∃ c : ℤ, slope = 2 * c ∧ c ^ 2 = x 0 ^ 2 := by
    rcases mul_eq_zero.mp factored with minusFactorZero | plusFactorZero
    · exact ⟨x 0, sub_eq_zero.mp minusFactorZero, rfl⟩
    · exact ⟨-(x 0), by linear_combination plusFactorZero, by ring⟩
  obtain ⟨c, slopeEq, constantEq⟩ := shiftExists
  refine ⟨c, fun i inside => ?_⟩
  calc
    x i ^ 2 = (i : ℤ) ^ 2 + slope * i + x 0 ^ 2 := sequenceModel i inside
    _ = ((i : ℤ) + c) ^ 2 := by
      rw [slopeEq, ← constantEq]
      ring

/-- The exact conditional pair of P.M94862:57–59, `w717313`. -/
theorem derivePowerfulAndSquareBounds : PowerfulAndSquareSequenceReduction := by
  intro G primitiveObstruction
  have monicObstruction := monicPowerfulBoundOfPrimitive primitiveObstruction
  exact ⟨monicObstruction, squareRigidityFromPowerfulBound monicObstruction⟩

end ConsecutiveSquareRigidityTeaching
