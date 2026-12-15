# The diagonal modular polynomial modulo a prime

For a prime `l`, the archive's diagonal modular polynomial satisfies

```text
Dₗ(X) ≡ −(X^l − X)²  (mod l).
```

Set `E = Dₗ + (X^l − X)²`. It suffices to show that every integer
coefficient of `E` is a multiple of `l`.

1. **Descend the expansion to a polynomial in j.** The source's
   corrected product expansion for `E(j)` has coefficients in the
   ideal `(1−ζ)` of the algebraic integers. Since `E(j)` is
   invariant under the modular group, its expansion descends to
   width one. The existing reconstruction lemma gives a polynomial
   `P` in j whose coefficients still lie in `(1−ζ)`.
2. **Descend the coefficient ideal to ℤ.** The uniqueness lemma
   for evaluation at j identifies the images of `P` and `E`
   as whole polynomials over ℂ. Injectivity of the coefficient
   embedding then identifies `P` with the integral polynomial
   `E` cast to the algebraic integers. The
   [cyclotomic contraction](README.md) shows that each coefficient
   of `E` is divisible by `l`, so its reduction is zero.

This is the congruence for the diagonal polynomial only. It does not
reprove the adjacent degree and leading-coefficient statements, or
the later two-variable Hecke polynomial correction.

## Source and replay

[Project 04, P.M15246:42–84](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M15246.lean#L42-L84),
in [part 5 of the original source archive](https://math.mit.edu/~drew/alpoge-anon-claude/source/Arithmetic_part5of14.tar.gz).
`diagonalModularPolyReduction` compares exactly against the original
`w891301`. The two explicit inputs retained from the archive are the
[corrected product expansion](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M46680.lean#L349-L364)
and [reconstruction from invariant q-coefficients](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M80859.lean#L15-L24).
The polynomial-level identification replaces the original conversions
over ℂ and back for each coefficient separately. The resulting
congruence is used in
[P.M38910:42](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M38910.lean#L42).

[CheckDiagonalCongruence.lean](CheckDiagonalCongruence.lean) checks
the exact type, binder modes and usual axioms, and requires both
descents and the readable contraction. It rejects delegation to either
original conclusion. Both local checkers run together:

```sh
python3 scripts/check_examples.py Notes/CyclotomicIdealContraction --plan
lake env python3 scripts/check_examples.py Notes/CyclotomicIdealContraction
```
