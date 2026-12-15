# A mode and a fallback for conditional-copy entropy

Let `X` and `Y` be independent summands with side observations `L` and `R`.
The joint observation `W` determines `L`, `R` and `X + Y` on the support.
Assume the conditional copies disagree in `X` with probability at most
`κ`, where `0 < κ ≤ 1/4`. The theorem bounds `H(X | W)` by

```text
κ(1 - log κ) + κ log 2 + √κ (H(X | L) + H(Y | R)).
```

## How the proof pays for an error

1. Choose a conditional mode whose error probability `p` is at most the
   conditional-copy disagreement. Give its outcome mass `1 - κ`.
2. Give the remaining mass to the average of two predictors: the left
   conditional law, and the right conditional law reflected by the observed
   sum. With observation `s = X + Y`, the latter scores a candidate `a`
   by the right law's probability at `s - a`. Both scores are constant on
   an observation fibre and their sum over its possible outcomes is
   at most one apiece. A zero-mass side fibre has zero scores; a
   positive-weight sample has positive scores at its observed outcomes.
3. On a correct prediction, the spike alone pays for the prediction.
   On an error, the fallback can charge either side's log loss, therefore
   it pays at most their minimum plus `log 2 - log κ`. The restricted
   product inequality bounds that minimum on the error event by
   `√p` times the average side entropy.

The [Lean proof](CopyDisagreementEntropy.lean) deliberately uses the full
mixture. The archived proof assigns exactly `1 - κ` at the mode and
uses the fallback only at other outcomes; the mixture is at least that
score and still has total mass at most one. The conditional log-loss
bound is the merged [teaching proof](ConditionalCrossEntropy.lean).
The mode-error and restricted-minimum facts remain explicit low-scope
imports from P.M07443 and P.M63642; the module also uses the elementary
product and fibre identities from P.M96991, not its reversible main
log-loss theorem.

## Exact source and use

| Original in project 03 | Reading declaration |
| --- | --- |
| [P.M46938 31–36, `w374373`](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-03/src/P/M46938.lean#L31-L36) | `CopyDisagreementEntropyBound` |
| [P.M58859 31–191, `w907906`](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-03/src/P/M58859.lean#L31-L191) | `entropyBoundFromRareCopyDisagreement` |
| P.M58859 14–29 | `totalCostLeCollisionBudget` (private) |

The original theorem consumes the full `EntropyBasics` proposition.
Only its nonnegativity clause is needed in this proof. The checker
also specializes the new estimate to the actual six-fact
[teaching proof](ConditionalEntropyLaws.lean) from P.M90936. That is
the second real application of those laws in
[P.M10633 48–51](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-03/src/P/M10633.lean#L48-L51).
The small-entropy contraction, combined threshold, and the final
sum–product statement are not translated here.


## Replay with the companion chapter

The [one focused threshold check](CopyEntropyThreshold.md#replay) also
compares this copy-disagreement theorem and its precise archive
interface. The checker verifies the specialization used downstream by
supplying the actual six finite-entropy laws. It checks that the
teaching proof uses the modal error bound, the restricted product
minimum estimate, and the merged conditional log-loss proof.

The driver replays original `P.M58859` in the same authenticated
archive projection as its clients. The narrow Edition closure is six
modules, not the original 921-module closure.
