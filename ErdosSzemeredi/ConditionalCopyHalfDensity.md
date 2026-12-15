# How half-density controls a tagged conditional-copy event

The observation sees only the first two coordinates of a uniform triple
`(a,b,c)`. Once a compatible pair of base points is fixed, every pair of
tags has the same weight. On a good first base point, if at least half the
first tags are admissible, requiring an admissible first tag costs at most
a factor of two. No nonempty support or strictly positive weight is assumed.

## Proof to read

The first proof separates a tagged pair into its compatible base pair
and its two tags, with an explicit inverse. The second keeps the common
factor from the second tag, compares the number of admissible first tags
with the number of all first tags, then sums over base pairs. There is
no division by a tag count.

## Source and use

| Original project-03 declaration | Teaching declaration |
| --- | --- |
| [P.M48111, lines 13–33, `w387988.w898504.w819970.w717247`](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-03/src/P/M48111.lean#L13-L33) | [`sumOverTaggedConditionalCopies`](ConditionalCopyHalfDensity.lean) |
| [P.M48111, lines 35–67, `w387988.w898504.w819970.w628330`](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-03/src/P/M48111.lean#L35-L67) | [`copyProbabilityLeTwiceOfHalfDenseTags`](ConditionalCopyHalfDensity.lean) |

The authority is [MIT archive part 4](https://math.mit.edu/~drew/alpoge-anon-claude/source/Arithmetic_part4of14.tar.gz),
member `Arithmetic/project-03/src/P/M48111.lean`, SHA-256
`ac630937f40f995f38268cf01616a3df9a8abe2436da5facfbdb5cfe932f749b`.
The teaching proof uses the existing finite-distribution definitions of
P.M77800 and no other teaching proof.

[P.M44599, lines 72–80](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-03/src/P/M44599.lean#L72-L80)
uses this inequality to keep separation while requiring enough
representations in the first copy's product fibre. This example does not
prove that downstream separation statement.

## Replay

From the repository root with its pinned Lean 4.34.1 and Mathlib:

```sh
python3 scripts/check_examples.py ErdosSzemeredi --plan
lake env python3 scripts/check_examples.py ErdosSzemeredi
```

[The comparison](CheckConditionalCopyHalfDensity.lean) checks both
complete types against the [reversible proof](../Edition/P/Consequences/C/ConditionalCopyFibreCounting.lean),
rejects reversible imports or proof dependencies, and audits the standard
axioms. The [pinned focused replay](https://github.com/aadrianvv/alpoge-lean-deobfuscated/actions/runs/49507631049)
passed those checks for the same Lean proofs.
