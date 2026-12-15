# When does a polynomial section replace a square-root counting bound?

Let `f,G ∈ ℚ[x,y]`. Suppose each integer point of `G = 0` outside a finite
set `E` has the form `(p₀(t),q₀(t))` with `t` an integer. The
[cofinite parametrization chapter](../CofiniteIntegralParametrization/README.md)
supplies this hypothesis for an irreducible curve with a nonconstant
polynomial parametrization. The new argument studies the distinct values of
`f` on these points, not the number of points.

Write `g = f(p₀,q₀)` and mark the finite set of values `V = f(E)`.
Any point with an unmarked value is outside `E`. Its value is therefore
`g(t)` at an integer `t`.

- If `g` has degree at least two, the original one-variable
  [derivative counting step](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-07/src/P/M20918.lean#L62-L127)
  bounds the number of unmarked values in `[-N,N]` by `C√N`. Add the
  at most `|V|` marked values; `N ≥ 1` absorbs that number into the constant.
- If `g = a X + b` has degree one, it need not have sparse values.
  Use the affine inverse `s = (X-b)/a` to make the single polynomial section
  `ℓ = (p₀ ∘ s, q₀ ∘ s)`. Then `f(ℓ(r)) = r`, and `ℓ(g(t))`
  recovers the original point. So once that section is excluded, every
  remaining value belongs to `V`.
- If `g` is constant, there is at most one value outside `V`, so no
  section is needed.

For example, on `y = x²` with `(p₀(t),q₀(t)) = (t,t²)`, the value
polynomial is linear for `f(x,y)=x`, and the section is `r ↦ (r,r²)`.
For `f(x,y)=y`, it is quadratic and the distinct integer-point values are
the nonnegative squares. The same curve can require different counting
branches for different choices of `f`.

## Sources and replay

[Project 07, P.M20918:196–272](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-07/src/P/M20918.lean#L196-L272), archive
`w412341` ([Edition:202–278](https://github.com/1337isnot1337/alpoge-lean-deobfuscated/blob/4c2c3777b52632187a8c2a64fc0f1ac8136a8aab/Edition/P/Arithmetic/C/CurveValueSqrtCounting.lean#L202-L278),
`CurveValueCount.sqrt_count_param_curve`), is the exact theorem.
The same module's [caller:274–282](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-07/src/P/M20918.lean#L274-L282)
first obtains `p₀,q₀,E` from the cofinite parametrization, as supplied by
[P.M00790:94](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-07/src/P/M00790.lean#L90-L98), then uses this branch.
The reading proof isolates the affine inverse and exhibits the finite-set
inclusions in the linear and constant cases. It retains the original
evaluation identities, the finite-exception bound and the higher-degree
derivative count. The hypothesis `PolyDerivLowerCount` remains explicit.

The [exact counting interface](https://github.com/1337isnot1337/alpoge-lean-deobfuscated/blob/4c2c3777b52632187a8c2a64fc0f1ac8136a8aab/Edition/P/Arithmetic/C/CurveValueSqrtCounting.lean#L196-L200)
allows a value when it has a point on the curve not captured by any listed
section at that value. It is not enough to exhibit some other point with
the same value on a section. This example does not count points on
nonparametrized curves, sum over all irreducible factors, or prove the
packing and pairing conclusions.

[Check.lean](Check.lean) compares the exact theorem type, checks a call to
the readable cofinite parametrization in the original branch order, and
audits the proof dependencies and axioms. With that preceding chapter in
place, run from the repository root:

~~~sh
python3 scripts/check_examples.py Notes/ParametrizedCurveValueCounts --plan
lake env python3 scripts/check_examples.py Notes/ParametrizedCurveValueCounts --record
python3 scripts/check.py
~~~
