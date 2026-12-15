# How the Skolem periods survive a drop in recurrence order

A zero last coefficient lowers the order after dropping the first
sequence value. Reusing the smaller-order periodicity requires two
separate changes:

1. The whole-sequence cutoff is a sum indexed by possible orders.
   Raising the order adds one new residue-class term and one to the
   cutoff. The added one pays for shifting both late indices back.
2. The smaller-order period divides the larger one. First reduce the
   congruence modulo the smaller period; then cancel the shift by one
   in both indices.

For a nonzero last coefficient, the new summand directly dominates the
given nonzero-last cutoff. All estimates concern the **zero predicate**
strictly past the cutoff, not equality of the recurrence values.

The [proof](Proof.lean) retains both archived hypotheses: the
[trailing-zero shift](../../SkolemZero/TrailingZeroShift.lean) and the
nonzero-last periodicity criterion. The latter is the output of
[project-03 P.M50225](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-03/src/P/M50225.lean#L20-L71),
which moves the class-index argument back to whole-sequence indices.
This step supplies neither arithmetic bound and does not assemble the
entire Skolem decision procedure.

| Archive declaration | Teaching proof |
| --- | --- |
| [P.M55575:9–15](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-03/src/P/M55575.lean#L9-L15), `w807252` | `torsionBoundNondecreasing` |
| [P.M55575:17–41](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-03/src/P/M55575.lean#L17-L41), `w306507` | `periodicZerosAtEveryOrder` |

[Proof.lean](Proof.lean) shares the published recurrence and cutoff
definitions; it does not import the original induction. The
[checker](Check.lean) imports that one reversible [reading-edition
module](../../Edition/P/Roth/R/RecurrenceZeroBoundInduction.lean),
compares both complete theorem types with their original proofs, and
checks the axiom and proof dependencies. Its dependency check allows
only the named shared reading-edition definitions, not an archived
theorem. The later
[P.M85133 assembly](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-03/src/P/M85133.lean#L27-L60)
uses this order induction in all five branches.

## Replay

From the repository root with its pinned Lean and Mathlib:

```sh
python3 scripts/check_examples.py Notes/SkolemOrderInduction --plan
lake env python3 scripts/check_examples.py Notes/SkolemOrderInduction
```

The comparison builds the original induction and its small project
import closure. Two statement-data modules in that closure import
`Mathlib`, so having the pinned Mathlib cache is useful. This is not a
build of the complete original Skolem statement.
