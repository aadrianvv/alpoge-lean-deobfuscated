# Why do at least κ/4 of the separated copies keep a large fibre?

Start with a uniform triple `(a,b,c)` in `A' × B × C`. The two
conditional copies share the key `(a+b, localBallFamily P n a)`.
A pair is separated if the difference of the two first coordinates is
outside the given valuation subgroup. Suppose this has probability
strictly greater than κ. The theorem keeps probability at least κ/4
even after requiring that the product fibre of the first copy's
`(a,c)` have at least `R₀` representations within the prescribed classes.

## The two losses

1. **Discard bad first rows.** For a stuck state, the bad locus occupies
   strictly less than κ/2 of `A'`. The first marginal of the copies is
   the original uniform law, so this same bound applies to the discarded
   mass. The supporting count cancels the identical number of possible
   `(b,c)` tails in every first row.
2. **Restrict the tags on the remaining rows.** On each non-bad first
   row at least half the `c` tags meet the fibre threshold. The copy
   key and separation do not use these tags. The half-density theorem
   therefore retains at least half the mass of the separated good rows.

Writing `E` for separation, `G` for a good first row and `L` for a
large fibre, the proof uses
`κ < P(E) ≤ P(E ∩ G) + P(¬G) ≤ 2 P(E ∩ L) + P(¬G)`
and `P(¬G) < κ/2`. Lean keeps the original weak conclusion
`κ/4 ≤ P(E ∩ L)` and the full `IsStuck` hypothesis.

[P.M81953, lines 122–127](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-03/src/P/M81953.lean#L122-L127)
uses this retained mass when applying its next prediction bound. The
import path is `Statements.ErdosSzemerediProved → P.M05309 → P.M81953 → P.M44599`.
This example proves just the probability bridge, not the prediction bound
or the published Erdős–Szemerédi statement.

## Exact source

| Reading | Original in project 03 |
| --- | --- |
| [`coupledSeparationWithLargeFibre`](CoupledSeparation.lean) | [P.M44599, lines 62–92, `w387988.w898504.w264029.w640760`](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-03/src/P/M44599.lean#L62-L92) |
| Event split, uniform row count, half-large tags | P.M44599, lines 17–24, 26–39, 41–60 |
| Probability law, event monotonicity, copy-weight nonnegativity | P.M43052, lines 16–35 |
| Copy marginals and tag restriction | Teaching versions of P.M90108, lines 55–83, and P.M48111, lines 35–67 |

The authority for P.M44599 and P.M43052 is
[MIT archive part 4](https://math.mit.edu/~drew/alpoge-anon-claude/source/index.html).
The checker gets their reversible declarations from the repository. It
compares the types definitionally, audits both axiom sets, and requires
the bridge to depend on both teaching components rather than on their reversible proofs.

## Focused replay

This is a downstream example. It requires the teaching
`ConditionalCopyMarginals.lean` and `ConditionalCopyHalfDensity.lean`
first. In the repository's pinned Lean 4.34.1 / Mathlib environment:

```sh
python3 ErdosSzemeredi/Replay/check_coupled_separation.py --plan
lake env python3 ErdosSzemeredi/Replay/check_coupled_separation.py
```

Add `--archive-dir DIR` to the second command to also verify the
downloaded MIT archive part 4 and its two original members. In all runs
the script checks SHA-256 on the two reversible source files before
generating temporary comparison inputs. It keeps all P.M44599
declarations and removes only its redundant architecture import; for
P.M43052 it keeps only reversible lines 21–40, the four needed lemmas.
All those declaration types and bodies are unchanged. The script builds
three low-scope external Lake targets (six Edition modules in their
combined closure), not the full P.M44599 import graph or entry theorem.
