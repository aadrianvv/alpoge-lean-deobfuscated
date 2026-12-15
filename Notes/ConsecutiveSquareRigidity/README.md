# From powerful values to consecutive squares

This is project 05's [P.M94862:11–59](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-05/src/P/M94862.lean#L11-L59).
The exact statement is [w288734](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-05/src/P/M89310.lean#L69-L70), the Edition
alias `PowerfulAndSquareSequenceReduction`:

```lean
∀ G, PrimitivePowerfulValueObstruction G →
  MonicPowerfulValueObstruction G ∧ EventualConsecutiveSquares (G 2)
```

The primitive-powerful obstruction is an input. Passing to monic
polynomials uses the multiplier one and the fact that monic polynomials
are primitive. Separability over $\mathbb Q$ gives a nonzero integer
discriminant by the retained P.M94846 result. A globally powerful value
is in particular powerful away from the exceptional integer.

For the square-sequence conclusion, take $M\ge G(2)$ and
$x\colon\mathbb N\to\mathbb Z$ such that the second difference of
$x_i^2$ is two for $i+2<M$. The monic quadratic
\[
  Q(X)=X^2+aX+x_0^2,\qquad a=x_1^2-x_0^2-1
\]
has the same two initial values and the same second difference.
Compare the two recurrences to get $Q(i)=x_i^2$ for every $i<M$.

If $Q$ had nonzero discriminant, the monic powerful-value obstruction
would exclude a full prefix of $G(2)$ powerful values. But all those
values are squares and therefore powerful. Thus its discriminant
vanishes. Keep the actual square constant term visible:
\[
  0=a^2-4x_0^2=(a-2x_0)(a+2x_0).
\]
Choose $c=x_0$ or $c=-x_0$ according to the zero factor. Then $a=2c$ and
$c^2=x_0^2$, so $x_i^2=(i+c)^2$ for $i<M$. This avoids the archive's
parity and factor-four cancellation steps. The conclusion describes
the squares, not the signs of the individual $x_i$.

There is no further growth lift in this step. The result remains
conditional on the original primitive obstruction, and $G(2)$ is
unchanged. It does not assert an unconditional square-sequence theorem.

## Exact source map

The Edition declarations are in `ArithmeticResults.HomogeneousMap`.
The original type aliases are retained in
[PowerfulValuesAndPolynomialRigidity](../../Edition/P/Consequences/P/PowerfulValuesAndPolynomialRigidity.lean#L67-L75).

| Project 05 archive | Edition | Teaching |
| --- | --- | --- |
| [P.M94862:11–12](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-05/src/P/M94862.lean#L11-L12), `w966997` | [16–17](../../Edition/P/Consequences/P/PowerfulValuesAndSquareRigidity.lean#L16-L17) | `powerfulSquare` |
| [P.M94862:14–23](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-05/src/P/M94862.lean#L14-L23), `w747545` | [19–28](../../Edition/P/Consequences/P/PowerfulValuesAndSquareRigidity.lean#L19-L28) | `squaresFollowQuadratic` |
| [P.M94862:25–30](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-05/src/P/M94862.lean#L25-L30), `w728012` | [30–35](../../Edition/P/Consequences/P/PowerfulValuesAndSquareRigidity.lean#L30-L35) | `monicPowerfulBoundOfPrimitive` |
| [P.M94862:32–55](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-05/src/P/M94862.lean#L32-L55), `w737227` | [37–60](../../Edition/P/Consequences/P/PowerfulValuesAndSquareRigidity.lean#L37-L60) | `squareRigidityFromPowerfulBound` |
| [P.M94862:57–59](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-05/src/P/M94862.lean#L57-L59), `w717313` | [62–64](../../Edition/P/Consequences/P/PowerfulValuesAndSquareRigidity.lean#L62-L64) | `derivePowerfulAndSquareBounds` |

[Check.lean](Check.lean) compares all five archived types and binder
modes, audits the actual proof inputs and standard axioms, and rejects
teaching proof dependencies on the original module. The later
polynomial-rigidity assembly is not part of this example.

```sh
python3 scripts/check_examples.py Notes/ConsecutiveSquareRigidity --plan
lake env python3 scripts/check_examples.py Notes/ConsecutiveSquareRigidity --record
python3 scripts/check.py
```
