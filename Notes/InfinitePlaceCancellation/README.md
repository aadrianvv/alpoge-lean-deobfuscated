# From a zero-sum cutoff to an infinite-place estimate

**Original mathematics:** Levent Alpöge, Anonymous and Claude, project 03.

The arithmetic input to the positivity argument is a *computable* lower bound
for an exponential-polynomial sum at an infinite place. This example derives it
from one explicit hypothesis: a computable zero-sum proximity bound.

### 1. Record cancellation at a marked place

Write $y$ for a list of nonzero terms and $S$ for its nonzero sum.
The ordinary coordinate forms give one copy of the relative logarithmic height
per coordinate. At the marked infinite place $w$, drop a coordinate realizing
$\|y\|_w$ and add the sum form. The omitted logarithmic loss was zero. The
new form adds the loss $\log(\|y\|_w/|S|_w)$, weighted by the place multiplicity.
The sum and the remaining coordinates still determine the missing coordinate.

[Frame.lean](Frame.lean) proves both formulas. It keeps existing proofs for
elementary omitted-coordinate independence, the form evaluations, and the
number-field product formula.

### 2. Bound that loss without changing the subspace estimate

[Step.lean](Step.lean) drops terms with zero evaluated coefficients, using the
recurrence zero threshold to rule out cancellation of the retained subsums.
If the loss is nonpositive, there is nothing to charge beyond the evaluation
budget. If it is positive, at least two terms survive. Prepend $-S$ and apply
the original zero-sum proximity estimate to **the very same frame** from the
first step. The lower and upper estimates have the common term $m h(y)$, where
$m$ is the number of retained terms. Cancel it, clear the field-degree
denominator, and use that the infinite-place multiplicity is at least one.
The coefficient height and the original numerical error estimate then turn
this logarithmic bound back into a lower bound for $|S|_w$.

The upper-defect calculation itself is not part of this example. We retain
the proximity hypothesis and the separate Edition lemmas that convert it
to radical and vanishing-ratio bounds. The latter are used to derive the
recurrence zero threshold; this is a different use of the same hypothesis.

### 3. Compute the original cutoff

[Proof.lean](Proof.lean) keeps one proximity witness $A$. Its recurrence zero
threshold is $R=\mathrm{exponentialZeroBoundConstant}(\kappa_{40}(A),G)$,
where $G$ is the existing non-torsion height-gap denominator. The final
witness is precisely `exponentialSumThreshold A R G`. Prove that this witness
is computable and that it is valid as two separate steps. In
[ComputableThreshold.lean](ComputableThreshold.lean), one fold over a bounded
prefix covers all three maxima. The recurrence prefix is strict; the two
outer prefixes include the endpoint because a retained subsum may use every
term. No cutoff or nondegeneracy hypothesis has been changed.

The export `InfinitePlaceArithmeticTeaching.computableInfinitePlaceBoundsFromProximity`
has type `ComputableZeroSumProximityBound → ComputableInfinitePlaceSumBounds`.
It neither proves that proximity premise nor uses the later generator
discriminant input. It is not the full positivity theorem.

## Exact passages

- [P.M33259:56–118](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-03/src/P/M33259.lean#L56-L118) (`w504821`) and
  [120–154](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-03/src/P/M33259.lean#L120-L154) (`w383989`):
  coordinate losses and the marked-place frame.
- [P.M11841:15–111](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-03/src/P/M11841.lean#L15-L111) (`w019465`),
  [245–282](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-03/src/P/M11841.lean#L245-L282) (`w291458`, `w075095`),
  and [284–289](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-03/src/P/M11841.lean#L284-L289) (`w774009`):
  the infinite-place step, computability of the numerical threshold, and the
  original five-input assembly, respectively. The finite-place alternative is
  outside the example.
- [P.M96370:20–22](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-03/src/P/M96370.lean#L20-L22) (`w547858`):
  how the original result supplies the frame, term selection, local height,
  and error estimates. This example leaves its remaining zero-sum proximity
  package explicit rather than invoking the original global proof.
- [P.M48687:85–88](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-03/src/P/M48687.lean#L85-L88),
  [124–128](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-03/src/P/M48687.lean#L124-L128), and
  [145–154](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-03/src/P/M48687.lean#L145-L154):
  the previously proved height-to-recurrence chain and computable gap.
  [P.M46085:39–46](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-03/src/P/M46085.lean#L39-L46) and
  [P.M29144:10–41](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-03/src/P/M29144.lean#L10-L41) supply the remaining
  arithmetic provenance. The frame and threshold definitions come from
  [P.M28522:19–26,75–90](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-03/src/P/M28522.lean#L19-L90).

## Replay

From the repository root with its pinned Lean and Mathlib:

```sh
python3 scripts/check_examples.py Notes/InfinitePlaceCancellation --plan
lake env python3 scripts/check_examples.py Notes/InfinitePlaceCancellation
```

[Check.lean](Check.lean) compares both frame declarations directly to the
Edition, checks the exact step and assembly contracts and the single-premise
export, and checks standard axioms and actual proof dependencies. This
ordinary replay builds only the direct-leaf reading example, not Effective
Subspace or the full positivity theorem. The archived step and assembly
can be compared separately by reconstructing their exact Edition passages
with the same leaf imports. No archived proof text is needed in the example.
