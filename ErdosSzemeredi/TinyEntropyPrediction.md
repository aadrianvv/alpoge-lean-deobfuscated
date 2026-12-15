# A prediction score when both sides have heavy modes

Given only the sum `s`, a candidate first summand `g` prescribes the
second summand `s - g`. The archive's tiny-entropy argument exploits
this by switching between four elementary score budgets. The law
functions are abstract here: this kernel does not construct the
conditional laws or average the resulting log losses.

| Regime | Score budget |
| --- | --- |
| Left tail `u` exceeds `δ` | Use the reflected right law `c₂(s - g)`, even if the right tail is also large. |
| Only the right tail `v` exceeds `δ` | Use the left law `c₁(g)`. |
| Both tails are small and `s = m₁ + m₂` | Reserve `1 - (u + v)` at `m₁`; use `(u + v)c₁(g)` elsewhere. |
| Both tails are small and the sum is incompatible | Reserve `1/3` each at `m₁` and `s - m₂`; use `c₁(g)/3` elsewhere. |

For an incompatible sum the two reserved candidates are distinct. A
reserve **replaces**, rather than adds to, the fallback at that candidate.
So finite mass is bounded by the reserve sum plus the whole scaled
fallback: `1 - (u+v) + (u+v)` in the compatible case, or `1/3 + 1/3 + 1/3`
in the incompatible case. The latter proof does not need to use distinctness
to overestimate the budget.

At the actually observed pair `(g,y)` the sum is `g+y`. If the sum matches
but `g` is off mode, then `y` is also off mode. The hypothesis
`c₁(g) ≤ u` in that branch and the positive observed mass force `u + v > 0`,
so the fallback is positive even though the original positivity theorem
does not assume `0 ≤ u`. Its negative log is at most twice the left
loss. For an incompatible sum a single miss lands at one of the
one-third reserves and costs `log 3`; a double miss pays the left loss
plus `log 3`. For a compatible pair of modes the large reserve costs at
most `2(u+v)` by `-log(1-t) ≤ 2t` for `0 ≤ t ≤ 1/2`.

## Exact source and scope

| Original in project 03, P.M79585 | Teaching declaration |
| --- | --- |
| 45–49, `w542286` | `tinyEntropyPredictionScore` |
| 54–57, `w282293` | `tinyEntropyScoreNonnegative` |
| 59–95, `w403055` | `tinyEntropyScoreSumLeOne` |
| 97–105, `w974208` | `tinyEntropyObservedScorePositive` |
| 112–168, `w820709` | `tinyEntropyScoreLogLoss` |

The predictor's **definition value** is unchanged. The four theorem
types are unchanged; their proofs are adapted. The separate large-reserve
log estimate is from P.M79585 28–35. The pointwise log-loss inequality
keeps the original factors of one, which mark the two factors in later
product expectations.

[P.M79585 309–319](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-03/src/P/M79585.lean#L309-L319)
uses the score, nonnegativity, finite normalization, and observed
positivity to apply conditional log loss.
[Lines 338–342](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-03/src/P/M79585.lean#L338-L342)
use the pointwise estimate before taking that expectation. Neither the
tiny-entropy contraction, its transfer under refined conditioning,
nor the Erdős–Szemerédi statement is proved here.

## Focused replay

Use the pinned Lean and Mathlib versions from the reading repository.
The authority is [official MIT archive part 5](https://math.mit.edu/~drew/alpoge-anon-claude/source/Arithmetic_part5of14.tar.gz),
member `Arithmetic/project-03/src/P/M79585.lean`.

```sh
python3 ErdosSzemeredi/Replay/check_tiny_entropy_prediction.py --plan
lake env python3 ErdosSzemeredi/Replay/check_tiny_entropy_prediction.py --archive-dir "$ARCHIVE_DIR"
```

If only the exact member bytes are available, use `--archive-member
M79585.lean` instead. Both paths verify the member SHA-256; only
`--archive-dir` verifies the whole archive. The driver replays original
lines 28–35 and 45–170 in a temporary module with Mathlib imports only.
The extra final lines only close the original scope. It builds no Edition
module. The checker compares the score definition and all four theorem
types, excludes source/Edition proof reuse on the teaching side, and
audits standard axioms on both versions. This nested replay is outside
the stock ErdosSzemeredi example receipt.
