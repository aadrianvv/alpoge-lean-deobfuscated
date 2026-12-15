# How much can a function change after a short shift?

Let `F` have bounded variation on `[0,T]`, and let `0 < h ≤ T`.
Then the integral of `|F(x)-F(x-h)|` over `[h,T]` is at most
`h` times the total variation on `[0,T]`.

Let `V(x)` be the variation from 0 to `x`. The pointwise change of
`F` between `x-h` and `x` is bounded by `V(x)-V(x-h)`.
Both `V` and `V+F` are monotone on the interval, so their difference
`F` is integrable there. This is how the Lean proof obtains the
integrability of the absolute change while preserving the original
theorem's measurability premise.

After translating the second integral, the integral of
`V(x)-V(x-h)` from `h` to `T` becomes the integral of `V` on
`[T-h,T]` minus the integral on `[0,h]`. These are two strips of
length `h`. Monotonicity bounds the difference by `h(V(T)-V(0))`.
Here `V(0)=0` and `V(T)` is the total variation. The two-strip
identity also works when the strips overlap.

## Source and replay

[Project zeros, P.M16279:11–60](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-zeros/src/P/M16279.lean#L11-L60),
[reading edition:16–65](https://github.com/1337isnot1337/alpoge-lean-deobfuscated/blob/c98b98ba0f692852fa58db5991c7b08d82b81d17/Edition/P/Zeta/B/BoundedVariationTranslationEstimate.lean#L16-L65).
The source theorem is `w706139`. The adapted proof uses the monotone
decomposition to obtain interval integrability and separates the
two-strip argument into a lemma for an arbitrary monotone function.

In [P.M24973:156–170](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-zeros/src/P/M24973.lean#L156-L170)
this estimate controls the overlap piece of a Laplace transform after
one shift by a half-period. The two short outside pieces are handled
separately. The [second chapter](Laplace.md) proves the resulting vertical
decay bound using this exact translation estimate.

From the repository root with its pinned Lean and Mathlib:

```sh
python3 scripts/check_examples.py Notes/BoundedVariationShift --plan
lake env python3 scripts/check_examples.py Notes/BoundedVariationShift
```

[Check.lean](Check.lean) compares the original theorem type and binder
modes, checks standard axioms only, and checks that the proof uses the
stated reduction without delegating to the original module.
