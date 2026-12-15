# From the Kloosterman fourth moment to a count

First write the fourth power as the product of a square and its
complex conjugate. Expanding each square gives **one ordered pair**.
For those two pairs, the phase difference separates into two parts:
the difference of the ordinary sums and the difference of the
reciprocal sums. Summing over the first frequency kills nonzero
ordinary-sum differences; summing over the second kills nonzero
reciprocal-sum differences. Each surviving quadruple contributes
`n²`, giving the exact moment identity.

This argument works for each nonzero modulus, not just primes. At
modulus 4, the units are 1 and −1, each its own inverse. The two
pair-sum classes have two ordered pairs each, so eight quadruples
survive. The total fourth moment is therefore `4² · 8 = 128`.

For prime modulus, the separate
[reciprocal-sum count](README.md) bounds the number of quadruples by
`3(p−1)²`. The final `primeFourthMomentBound` corollary simply feeds
that already proved count into the exact identity. It is not the
pointwise three-quarter-power estimate.

## Source and scope

Numbered archive copies of `P.M78138` and `P.M18736` are identical
across projects 04, 06 and 07. The two mirror hashes below match the
verified inventory. For project 04, use the [MIT source
archives](https://math.mit.edu/~drew/alpoge-anon-claude/source/index.html),
parts 6 and 5, respectively.

| Source | Original name | Full SHA-256 | Excerpt SHA-256, with final LF |
| --- | --- | --- | --- |
| [P.M78138:42–54](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M78138.lean#L42-L54) | `ZMod.w268769` | `ebe5ccf0a28f0924b13feb5eba3c5ed06bc0be55d36e6fe40ba2f0ef7fcc7906` | `39418ba8b16af7eba6c991a0e8c5102abf005b1180bf8b0b598920bf68060c2c5` |
| [P.M18736:9–10](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M18736.lean#L9-L10) | `ZMod.w109723` | `d2bda4f2f58bff2967d6d2e77b1b7c25b95599e3206c6afb3f445578851de5b2` | `2287b15a25a7d8e8531360f344a75b8c3f56d6bdf97ddf42dd3facf221422d32` |

The [Edition moment](https://github.com/1337isnot1337/alpoge-lean-deobfuscated/blob/2a30040c2b2cd43d7b3d98da236d97af922ce932/Edition/P/AdditionalResults/K/KloostermanFourthMomentIdentity.lean#L47-L59)
is `ZMod.kloosterman_fourth_moment`. The source expansion groups the
four factors by explicit reordering; the adapted proof groups two
pairs at the start and isolates orthogonality as a two-frequency
lemma. [P.M88689:41–47](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M88689.lean#L41-L47)
uses the identity and the counted quadruples. The adapted corollary
only supplies their total-moment bound; the orbit argument for
individual frequencies is left untouched.

The exact Edition closure is three project modules
(`P.M78138`, `P.M18736`, `P.M96949`) with selective Mathlib imports.
Only the new checker imports the Edition. The adapted moment imports
the merged teaching count, not the original moment or original count.

Inspected upstream `2a30040`, full public claim #145 and
other open claims, then the actual changed files of newly open #146
(Skolem only). No duplicate P.M78138 work surfaced.

## Replay

From the repository root, with the pinned Lean 4.34.1 and Mathlib
`d13f23b723b8a846827a245b89c10fc7d3f11612` cache, place the two files
beside the merged reciprocal-sum example:

```sh
python3 scripts/check_examples.py KloostermanMoments --plan
lake env python3 scripts/check_examples.py KloostermanMoments
