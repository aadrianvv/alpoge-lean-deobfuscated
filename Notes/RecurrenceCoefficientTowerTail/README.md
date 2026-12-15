# From both numerical frontiers to the recurrence coefficient

This is a numerical comparison for the fixed recurrence coefficient, not
a proof of the separate arithmetic theorem that makes it a valid zero
bound. The final tower has bottom entry `n + e + d + 440`.

There are two ways to enter this chapter:

- At the **340 frontier**, give the earlier numerical K30 estimate at a
  chosen kernel. [Assembly.lean](Assembly.lean) deduces the recurrence
  bound. The original comparison specializes this to the literal
  archive kernel without reproving the supplied estimate.
- At the **150/90 frontier**, give the two earlier bounds on the relation
  size and auxiliary cost, with allowances 150 and 90. At the literal
  fixed prime threshold, the existing block and prime growth estimates
  combine them in [Frontier.lean](Frontier.lean). The second
  [original comparison](ReplayFrontier.py) supplies that proof directly
  to Assembly and checks the same final coefficient.

## Read the allowances from left to right

**150 → 160 → 190 → 320 → 340 → 370/380 → 400/420 (+20)**

| Allowance | What changes |
| --- | --- |
| 150 → 160 | Square the relation-system size and multiply by five. |
| 160 → 190 | Shift the bottom by 160 to apply the zero-allowance block estimate; restoring it costs 30. The height is still three. |
| 190 → 320 | Shift the bottom by 190 to apply the zero-allowance prime growth estimate; restoring it costs 130. This is the one increase to height four. |
| 320 → 340 | Multiply the prime-selection and auxiliary factors, with the original successor margins. Add the volume and degree terms. The auxiliary input's allowance is 90, raised from height one. |
| 340 → 370/380 | The wedge sum has exactly `n` terms, one for each `k<n`; put them at the same shifted bottom. Then feed the two transformed inputs into the wedge theorem and add the K39 correction. |
| 380 → 400/420 | At zero, K40 still calls K39 at `(0+1)*(n.choose 2+1)`. The recurrence takes a **maximum**, not another sum, of this zero-parameter bound on the same strict prefix. Raise the height-gap denominator from height one and bound the linear and squared terms separately. |
| 420 + 20 | The bottom entry is chosen to be `n+e+d+20`. Its 420-unit allowance gives the published `n+e+d+440`. |

The strict prefix arguments allow `n=0`. The two K39 input
subtractions are on naturals; the proof uses their inequalities, not
an uncancelled `(x-1)+1=x` at zero. The same coefficient and bounds
appear on both paths.

## Original statements and bounded replay

Original mathematics: Alpöge, Anonymous and Claude, project 03
[P.M15024:208–360](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-03/src/P/M15024.lean#L208-L360).
Retained earlier proofs are [208–223](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-03/src/P/M15024.lean#L208-L223),
`w221187`, and [225–246](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-03/src/P/M15024.lean#L225-L246), `w755211`.
The [crossing to 340](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-03/src/P/M15024.lean#L248-L258), `w711293`, is separate
from the [wedge/K39 proof](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-03/src/P/M15024.lean#L260-L320) and
[K40/recurrence tail](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-03/src/P/M15024.lean#L322-L360).
See the named counterparts in
[`P.Roth.E.ExplicitSubspaceTowerBound`](../../Edition/P/Roth/E/ExplicitSubspaceTowerBound.lean).

Run either comparison with pinned Lean and Mathlib objects; neither
command builds the large original endpoint or writes source fixtures.
The first starts at 340, while the second checks the literal 150/90
specialization and the assembled recurrence theorem. The known growth
estimates do not supply the separate prime-selection or recurrence-validity
arguments.

```sh
lake env python3 Notes/RecurrenceCoefficientTowerTail/ReplayLegacy.py --legacy-only
lake env python3 Notes/RecurrenceCoefficientTowerTail/ReplayFrontier.py
```
