# Upper bound for the selected progression product

Let `T` be thirty selected indices of the progression `n+i*d` of length
`k`, with last term `H = n+(k-1)*d`. Write `rad` for the product of the
distinct prime divisors. Assume that
`rad(n+i*d)^10 ≤ k^6*H^5` for every `i ∈ T`, and that `k^3 ≤ H^2`.
Then `rad(∏_{i∈T} (n+i*d)) ≤ H^27`.

1. **Count each prime once.** For nonzero factors, the prime support of a
   product is their union. Keep all primes of the first factor and add
   only the new primes of the second factor. Adding the shared primes
   back can only increase the product. The zero case uses the source
   convention `rad(0) = 1`. Repeating this gives submultiplicativity
   for a finite product.
2. **Use the height comparison before multiplying.** Squaring
   `k^3 ≤ H^2` and multiplying by `H^5` gives `k^6*H^5 ≤ H^9`.
   The source takes the thirty products first and then compares
   `k^180` with `H^120`; the exponent budget is the same.
3. **Multiply and cancel.** The tenth power of the product radical is
   at most the product of the thirty tenth powers of the term radicals,
   hence at most `H^(9*30) = (H^27)^10`. Strict monotonicity of the tenth
   power on naturals gives the claim.

The per-term estimates, card and height comparison are premises. No
window selection, termwise proof, endpoint inequality, abc result or
Szpiro theorem is supplied here. The proof file is independent of the
selected-window teaching modules.

## Source and comparison

The source is project 05 of the original Lean archive. These files adapt only the listed passage.

| Archive | Reversible Edition | Adapted proof |
|---|---|---|
| [P.M10450, 23–24][one], `w310170` | [ProgressionEndpointRadicalThreshold, 28–29][read-one] | `radicalOneLeOne` (private) |
| [P.M10450, 26–41][mul], `w110958` | [ProgressionEndpointRadicalThreshold, 31–46][read-mul] | `radicalMulLe` (private) |
| [P.M10450, 120–135][product], local `w051453` | [ProgressionEndpointRadicalThreshold, 125–140][read-product] | `selectedProductRadicalUpperBound` |

The product judgment has no separate original declaration.
`OriginalSelectedProductBound.lean` is a comparison fixture. The generator
checks the Git blob of the Edition source file, copies the two private
lemmas and the unchanged local proof steps, and supplies the explicit
context. It closes the per-term and result types by substituting the
original values of `H` and `R`. The checker compares the two private lemma
types and the closed product type, preserves binder modes, allows only
standard axioms, and rejects proof dependence on the fixture. The
endpoint modules are not loaded.

## Replay

From the repository root, keep the existing Lean 4.34.1 toolchain and
Mathlib revision `d13f23b723b8a846827a245b89c10fc7d3f11612`. Check the
fixture against its source, inspect the build plan, and run the
ordinary teaching-example runner:

```sh
python3 Notes/ProgressionProduct/extract_selected_product_bound.py |
  cmp - Notes/ProgressionProduct/OriginalSelectedProductBound.lean
python3 scripts/check_examples.py Notes/ProgressionProduct --plan
lake env python3 scripts/check_examples.py Notes/ProgressionProduct
```

The only directly named Edition target is
`P.Consequences.A.ArithmeticProgressionPowerDefinitions`. Its closure
contains six Edition modules and reaches umbrella Mathlib through the
shared abc statement. Use the existing Mathlib cache rather than
building any default targets. No other teaching topic is needed.

[one]: https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-05/src/P/M10450.lean#L23-L24
[mul]: https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-05/src/P/M10450.lean#L26-L41
[product]: https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-05/src/P/M10450.lean#L120-L135
[read-one]: https://github.com/1337isnot1337/alpoge-lean-deobfuscated/blob/a014bbcef34e1f13f4c7980df8fe028d109fe8fb/Edition/P/Consequences/P/ProgressionEndpointRadicalThreshold.lean#L28-L29
[read-mul]: https://github.com/1337isnot1337/alpoge-lean-deobfuscated/blob/a014bbcef34e1f13f4c7980df8fe028d109fe8fb/Edition/P/Consequences/P/ProgressionEndpointRadicalThreshold.lean#L31-L46
[read-product]: https://github.com/1337isnot1337/alpoge-lean-deobfuscated/blob/a014bbcef34e1f13f4c7980df8fe028d109fe8fb/Edition/P/Consequences/P/ProgressionEndpointRadicalThreshold.lean#L125-L140
