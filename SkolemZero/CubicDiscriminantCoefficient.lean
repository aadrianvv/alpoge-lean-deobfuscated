import Mathlib.Computability.Partrec

/-!
# Compute the cubic discriminant coefficient

The coefficient is determined by the field degree, not by the number of
generators. To compute it, square the degree, multiply by the degree once
more, then multiply by two. Each operation is primitive recursive; the
resulting unary computation can be applied to the second input coordinate.

Source: [project-03 P.M83133, line 9](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-03/src/P/M83133.lean#L9)
and [P.M59839, lines 14–17](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-03/src/P/M59839.lean#L14-L17).
This establishes computability of the coefficient only. The arithmetic
proof that it bounds the discriminant is a separate theorem.
-/

namespace SkolemZeroTeaching

-- Project 03 · P.M83133 · line 9
/-- The coefficient depends only on the degree of the field. -/
def cubicDiscriminantCoefficient (_generatorCount fieldDegree : ℕ) : ℕ :=
  2 * fieldDegree ^ 3

private theorem twiceCubePrimrec : Primrec (fun degree : ℕ => 2 * degree ^ 3) := by
  have squarePrimrec : Primrec (fun degree : ℕ => degree * degree) :=
    Primrec.nat_mul.comp Primrec.id Primrec.id
  have cubePrimrec : Primrec (fun degree : ℕ => degree ^ 3) := by
    refine (Primrec.nat_mul.comp squarePrimrec Primrec.id).of_eq ?_
    intro degree
    change degree * degree * degree = degree ^ 3
    rw [show (3 : ℕ) = 2 + 1 from rfl, pow_succ, pow_two]
  exact Primrec.nat_mul.comp (Primrec.const 2) cubePrimrec

-- Project 03 · P.M59839 · lines 14–17
/-- Project to the degree and compute its scaled cube. -/
theorem computableCubicDiscriminantCoefficient :
    Computable fun dimensions : ℕ × ℕ => cubicDiscriminantCoefficient dimensions.1 dimensions.2 :=
  (twiceCubePrimrec.comp Primrec.snd).to_comp

end SkolemZeroTeaching
