# Radical bounds for a selected progression window

Fix a progression `n+i*d` whose full product is an `l`th power, with
positive coprime `n,d` and `l ≥ 2`. Let `T` be thirty indices below the
length `k` in the half-open window `[j,j+600)`. Suppose each selected term
has small-prime radical `r(i)` (the product of its distinct prime divisors
below `k`) with `r(i)^5 ≤ k^6`. Let `H = n+(k-1)*d`
be the last term. The same selection yields two different estimates.

1. **Lower bound on the selected product radical.** Use the integer
   polynomial `∏ (X+t)` over the offsets `t = i-j`. Its roots are
   distinct, its degree is 30 and its coefficients are bounded by
   `600^30`. Shift the base to `a' = n+j*d` to preserve the product and
   coprimality with `d`. The homogeneous radical hypothesis with
   auxiliary parameter 1 now gives
   `max(a',d)^(55/2) ≤ K(30,600^30,1) * rad(∏_{i∈T}(n+i*d))`.
   The proof takes that homogeneous hypothesis as input.
2. **Upper bound on each selected term's radical.** A prime at least
   `k` can divide only one term; the perfect-power hypothesis then
   forces its square to divide that term. Retain the Edition proof of
   this implication. Compare prime powers in the term's factorization:
   a large prime supplies two copies itself; a small prime gets a
   second copy from the correction `r(i)`. This gives
   `rad(n+i*d)^2 ≤ r(i) * (n+i*d)`. Replace the term by `H`, take fifth
   powers and use the small-prime bound to obtain
   `rad(n+i*d)^10 ≤ k^6 * H^5`.

The upper estimate here is **per term**, not on the whole product.
This example does not produce the window, aggregate the term bounds,
prove an endpoint inequality, or prove the homogeneous radical
hypothesis. The product-level argument starts at P.M10450 line 120.

## Source and comparison

The source is project 05 of the original Lean archive. The adaptations compare against the reversible
Edition without editing it.

| Archive | Edition and scope | Teaching proof |
|---|---|---|
| [P.M99394, 11–25][product], `w061156` | [RadicalBoundForProgressionProducts, 16–30][read-product], exact named type | `radicalBoundForProgressionProduct` |
| [P.M95054, 10–33][square], `w464920` | [RadicalSquareWithSmallPrimeCorrection, 15–38][read-square], exact named type | `radicalSquareLeSmallPrimeCorrection` |
| [P.M10450, 86–109][shift] and [136–137][exponent] | [ProgressionEndpointRadicalThreshold, 91–114 and 141–142][read-window], specialized lower bound | Lower component of `selectedWindowRadicalEstimates` |
| [P.M10450, 54–56][height] and [111–119][term], local `w062432` | [ProgressionEndpointRadicalThreshold, 59–61 and 116–124][read-window], closed local upper bound | `selectedTermRadicalUpperBound` |
| [P.M70379, 18–42][primes], `w463703` | [LargePrimesInPerfectPowerProgressions, 23–47][read-primes], retained input | `large_prime_sq_dvd_progression_term` (Edition) |

The two P.M10450 judgments are local, not named original theorems.
`OriginalSelectedWindow.lean` is a comparison fixture. The generator
checks the Git blob of the Edition source file, copies the relevant
local proof steps unchanged, and supplies their explicit context.
For the upper type it reads the original assertion and substitutes
the original value of `H`. For the pair it states the specialized lower
bound after the source's final rewrite and pairs it with the upper
bound. The pairing is a teaching interface, not a purported source
declaration. The checker compares the four types, preserves binder
modes, allows only standard axioms, and rejects proof dependence on the
two original radical proof modules or the fixture. The endpoint
modules are not loaded.

## Replay

From the repository root, keep the existing Lean 4.34.1 toolchain and
Mathlib revision `d13f23b723b8a846827a245b89c10fc7d3f11612`. Check the
fixture against its source, inspect the build plan, and run the
ordinary teaching-example runner:

```sh
python3 Notes/ProgressionRadicals/extract_selected_window.py |
  cmp - Notes/ProgressionRadicals/OriginalSelectedWindow.lean
python3 scripts/check_examples.py Notes/ProgressionRadicals --plan
lake env python3 scripts/check_examples.py Notes/ProgressionRadicals
```

The six directly named Edition targets have twelve Edition modules in
their combined dependency closure. That closure reaches umbrella Mathlib
via the shared abc statement. Use the existing Mathlib cache rather than
building any default targets. Neither progression endpoint file is
needed.

[product]: https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-05/src/P/M99394.lean#L11-L25
[square]: https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-05/src/P/M95054.lean#L10-L33
[shift]: https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-05/src/P/M10450.lean#L86-L109
[exponent]: https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-05/src/P/M10450.lean#L136-L137
[height]: https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-05/src/P/M10450.lean#L54-L56
[term]: https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-05/src/P/M10450.lean#L111-L119
[primes]: https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-05/src/P/M70379.lean#L18-L42
[read-product]: https://github.com/1337isnot1337/alpoge-lean-deobfuscated/blob/d259d52913ce75c7a5448c95062060827541898f/Edition/P/Consequences/R/RadicalBoundForProgressionProducts.lean#L16-L30
[read-square]: https://github.com/1337isnot1337/alpoge-lean-deobfuscated/blob/d259d52913ce75c7a5448c95062060827541898f/Edition/P/Consequences/R/RadicalSquareWithSmallPrimeCorrection.lean#L15-L38
[read-window]: https://github.com/1337isnot1337/alpoge-lean-deobfuscated/blob/d259d52913ce75c7a5448c95062060827541898f/Edition/P/Consequences/P/ProgressionEndpointRadicalThreshold.lean#L91-L142
[read-primes]: https://github.com/1337isnot1337/alpoge-lean-deobfuscated/blob/d259d52913ce75c7a5448c95062060827541898f/Edition/P/Consequences/L/LargePrimesInPerfectPowerProgressions.lean#L23-L47
