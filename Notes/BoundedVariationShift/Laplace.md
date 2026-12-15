# Why a half-period shift makes a Laplace transform decay

For a measurable real function `F` of bounded variation on `[0,T]`,
write `L(a+it)=∫₀ᵀ F(x) exp((a+it)x) dx`. The bound is
`|L(a+it)| ≤ C/(1+|t|)` for `a` in a fixed real interval.

At large frequency, take `h=π/|t|`, so `0<h≤T` and shifting the
oscillation by `h` changes its sign. Put `q=exp(ah)>0` and
`g(x)=F(x) exp((a+it)x)`. Splitting the original and shifted intervals
gives `(1+q)L` as three terms: the integral of `g` on `[0,h]`,
the integral of `g(x)+qg(x-h)` on `[h,T]`, and the integral of
`qg(x-h)` on `[T,T+h]`.

On the overlap, the sum equals `(F(x)-F(x-h)) exp((a+it)x)`.
The [bounded-variation translation bound](README.md) pays for it:
if `E` bounds `exp(ax)` on the interval and `V` is the variation,
its norm is at most `EhV`. Both ends, before their coefficients
`1,q` are applied, are at most `BEh`, where `B` bounds `|F|`.
Dividing by `1+q` makes the two end coefficients add to one, so one
`BEh` pays for both ends. The overlap contributes at most `EhV`.
The original existential statement follows since `h=π/|t|`;
at bounded frequencies the direct integral estimate supplies the
other part of the uniform constant.

## Source and replay

[Project zeros, P.M24973:14–196](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-zeros/src/P/M24973.lean#L14-L196)
([Edition:19–201](https://github.com/1337isnot1337/alpoge-lean-deobfuscated/blob/2d209692d3d8e34cc6c0d3f82d1124e23cd5475f/Edition/P/Zeta/L/LaplaceVerticalDecay.lean#L19-L201)).
The named source theorem is `w633114`. Its transform is the definition
`w293982` in [P.M05692:14–15](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-zeros/src/P/M05692.lean#L14-L15).
The [exact archived call to the translation estimate](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-zeros/src/P/M24973.lean#L156-L170)
is kept via the teaching counterpart. The adaptation reorganizes
the final end-strip estimates using their normalized weights.
Downstream, [P.M96366:117–139](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-zeros/src/P/M96366.lean#L117-L139)
multiplies two such decay bounds to show integrability of the twisted
correlation transform. That subsequent contour/inversion argument is
not part of this chapter.

Run the shared chapter check from the repository root with its pinned
toolchain:

```sh
python3 scripts/check_examples.py Notes/BoundedVariationShift --plan
lake env python3 scripts/check_examples.py Notes/BoundedVariationShift
```

[CheckLaplace.lean](CheckLaplace.lean) checks the transform definition,
the exact theorem type and binder modes, standard axioms only, and use
of the half-wave identity, normalized boundary strips and previous
variation proof without depending on the original proof modules.
