# How the recurrence coefficient fits its tower

The fixed recurrence coefficient combines a zero-sum cutoff with a
height-gap denominator. This chapter reads only the numerical comparison,
not the proof that the coefficient actually bounds zeros.

## The three steps

1. **Shift the input before calling K39.** Even at zero, K40 evaluates K39
   at `(0 + 1) * (n.choose 2 + 1)`. The 10-unit allowance is passed
   as a shift of the tower's bottom entry, then restored. Adding
   `2 * n * n` puts the result below the unchanged height-four budget 400.
2. **Use that envelope for the strict prefix.** The maximum runs over
   `m < n`, not `m ≤ n`. The bound works on the empty prefix as well.
   The denominator needs only height one: `6 ^ d ≤ 2 ^ (3 * d) ≤ 2 ^ (2 ^ y)`.
   Raise that bound to height four and account for the linear and squared
   terms separately. The two budgets are 404 and 24; addition costs two
   more units, so the resulting budget 406 fits in the original 420.
3. **Choose the bottom entry.** With `y = n + e + d + 20`, the 420-unit
   allowance is precisely the published tower argument `n + e + d + 440`.

The earlier numeric K39 estimate stays explicit in [the proof](Proof.lean)
as `Kappa39Envelope`. It is not a zero-sum or recurrence-validity
assumption in disguise. The archive derives that estimate separately.
The original `explicit_rec_bound_valid` also uses the independent
proof `default_rec_bound_valid` of arithmetic validity; neither proof
is being replaced here. [ExplicitSkolemTowerCutoff](../ExplicitSkolemTowerCutoff/README.md)
uses this public recurrence coefficient as an input to a different
comparison for the entire Skolem cutoff.

## Archive map and replay

Original mathematics: Alpöge, Anonymous and Claude, project 03
[P.M15024:322–360](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-03/src/P/M15024.lean#L322-L360).
The exact machine statements are in
[`P.Roth.E.ExplicitSubspaceTowerBound`](../../Edition/P/Roth/E/ExplicitSubspaceTowerBound.lean).

| Archive | Passage |
| --- | --- |
| [322–331](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-03/src/P/M15024.lean#L322-L331), `w645837` | Zero-parameter cutoff in budget 400 |
| [333–352](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-03/src/P/M15024.lean#L333-L352), `w783473` | Denominator, strict prefix and the recurrence coefficient in budget 420 |
| [354–360](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-03/src/P/M15024.lean#L354-L360), `w288640` | The explicit tower bound, with bottom entry `n + e + d + 440` |

The [stock checker](Check.lean) checks the three exact numeric contracts
and actual proof stages. It does not import the large `P.M15024` endpoint.
The [original comparison](ReplayLegacy.py) verifies the Edition blobs
and compares genuine selected original bodies with the new proof at
the **literal default coefficient**, supplying both with the same earlier
numeric K39 theorem as an explicit input. It never writes original Lean
source into the checkout. It does not run the separate number-field and
zero-sum arguments that make the fixed coefficient valid.

```sh
python3 scripts/check_examples.py Notes/RecurrenceCoefficientTowerTail --plan
lake env python3 Notes/RecurrenceCoefficientTowerTail/ReplayLegacy.py
lake env python3 scripts/check_examples.py Notes/RecurrenceCoefficientTowerTail
```
