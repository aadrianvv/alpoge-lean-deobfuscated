# From the K30 tower estimate to the recurrence coefficient

This chapter compares the **number** used in the fixed recurrence bound
with the explicit tower whose bottom entry is `n + e + d + 440`.
It starts with the archive's earlier five-input estimate for K30, at
height four and allowance 340. This estimate is numerical. The separate
number-field and zero-sum results that prove the coefficient actually
bounds zeros are not part of this chapter.

## Follow one tower through five bounds

1. **Count the wedge terms.** For every `k < n`, the five K30 inputs
   are the binomial coefficient, `(n + 1)^n`, the degree, the shifted
   exponent, and the volume index. One shift of the bottom entry by 20
   lets the same earlier estimate bound every term. The strict prefix has
   exactly `n` terms, so its sum costs only two more allowance units. The
   other wedge factors are low in the tower, and K37 fits allowance 370.
2. **Feed two transformed inputs into the wedge bound.** The K39
   formula takes `R = n + 1` and `Cₛ = 0`. Both shifted inputs contain
   natural-number subtraction. The proof uses `x - 1 ≤ x` rather than
   cancelling a subtraction at zero. A separate low-height correction
   gives the same height-four bound, with allowance 380.
3. **Shift again at K40.** The zero-parameter K40 bound still evaluates K39
   at `(0 + 1) * (n.choose 2 + 1)`. The 10-unit input allowance shifts the
   bottom entry once. Restoring it and adding `2 * n * n` puts K40
   below the unchanged allowance 400.
4. **Take a prefix maximum and control the two terms.** This time the prefix
   operation is a maximum, not a sum. The height-gap denominator only
   needs height one: `6 ^ d ≤ 2 ^ (3 * d) ≤ 2 ^ (2 ^ y)`. Raise it to
   height four and account for the linear and squared terms separately.
   Their allowances 404 and 24 combine to 406, below the original 420.
5. **Choose the bottom entry.** With `y = n + e + d + 20`, the 420-unit
   allowance is precisely `n + e + d + 440`.

The [wedge and proximity proof](WedgeAndProximity.lean) supplies the sole
estimate needed by the [K40 and recurrence proof](Proof.lean).
[Assembly.lean](Assembly.lean) joins them at the same chosen kernel.
None of these proof steps introduces `2 ≤ n` or another assumption
that would exclude the empty prefix.

## Archive map and replay

Original mathematics: Alpöge, Anonymous and Claude, project 03
[P.M15024:248–360](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-03/src/P/M15024.lean#L248-L360).
Named originals in
[`P.Roth.E.ExplicitSubspaceTowerBound`](../../Edition/P/Roth/E/ExplicitSubspaceTowerBound.lean).

| Archive | Passage |
| --- | --- |
| [248–258](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-03/src/P/M15024.lean#L248-L258), `default_kappa30_below` | Earlier numeric 340-envelope, still supplied |
| [260–292](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-03/src/P/M15024.lean#L260-L292), `w680358` | Shared shift, strict prefix sum and wedge coefficient in budget 370 |
| [294–320](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-03/src/P/M15024.lean#L294-L320), `w407082` | Proximity coefficient K39 in budget 380 |
| [322–331](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-03/src/P/M15024.lean#L322-L331), `w645837` | Zero-parameter cutoff in budget 400 |
| [333–352](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-03/src/P/M15024.lean#L333-L352), `w783473` | Denominator, strict prefix maximum and recurrence coefficient in budget 420 |
| [354–360](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-03/src/P/M15024.lean#L354-L360), `w288640` | Explicit public tower, bottom entry `n + e + d + 440` |

The [stock checker](Check.lean) checks the selected numerical
contracts and the whole final coefficient, including the exact earlier
premise, denominator, K39/K40 reindexing and strict prefix maximum.
The [original comparison](ReplayLegacy.py) verifies the Edition blobs
and compares genuine original bodies with the new proof at the
**literal default K30 kernel**. The earlier theorem's exact header is
checked; its proof is supplied, not replayed. The standalone
legacy command only needs the pinned Lean and Mathlib objects, not
a build of the large original endpoint. No generated Lean source is
written to the checkout.

```sh
python3 scripts/check_examples.py Notes/RecurrenceCoefficientTowerTail --plan
lake env python3 Notes/RecurrenceCoefficientTowerTail/ReplayLegacy.py
lake env python3 scripts/check_examples.py Notes/RecurrenceCoefficientTowerTail
```

[ExplicitSkolemTowerCutoff](../ExplicitSkolemTowerCutoff/README.md)
uses this public recurrence coefficient as an input to a different
comparison for the entire Skolem cutoff.
