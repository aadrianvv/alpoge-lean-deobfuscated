# A teaching translation of Skolem Positivity

These files adapt selected Lean proof modules from Alpöge, Anonymous and
Claude's project 03. The published statements and reversible reading library
are unchanged. The adaptation separates the mathematical steps and gives the
assumptions, intermediate facts and dependent witnesses descriptive names.
It does not prove a new positivity theorem.

The [source map](SourceMap.md) follows the argument all the way to
[the unchanged published proposition](PublishedStatement.lean), and
[the input notes](RecurrenceInputNotes.md) explain the recurrence conventions.
The full teaching target is under development; compiling one passage does
not certify the end-to-end entry.

The optional Lake target leaves the default repository build untouched.
To check the teaching entry and its final axiom set, run:

```sh
lake build +SkolemPositivity.CheckPublishedStatement
```

## First passage: from class estimates to decisions

[ClassificationAssembly.lean](ClassificationAssembly.lean) translates all three
declarations in `P.M44675`. It continues to import the original interface in
`P.M16422` (the renamed `ClassificationProofPlanStatements`). It does not derive
the arithmetic estimates assumed by that interface.

| Original declaration | Original lines | Teaching declaration |
| --- | ---: | --- |
| `w618086` | 7–11 | `restrictClassDichotomy` |
| `w326491` | 13–32 | `stableOrOscillatingOfDominantDegreeZero` |
| `w462769` | 34–66 | `assemblePositivityClassification` |

The first result keeps the same two computable cutoffs when the input promise
is strengthened. The second uses degree zero to replace each dominant
polynomial by its constant coefficient. The final result builds the general
tame-class decision procedures once and specializes them: for order at most
five, the sum of the dominant multiplicities is bounded by the total
multiplicity, which in turn is bounded by the order.

[CheckClassificationAssembly.lean](CheckClassificationAssembly.lean) compares
all three complete declaration types with the reversible reading version and
rejects additional axioms. This is a draft and is not counted as checked in
the repository's progress tables.

From the repository root, with the pinned toolchain and Mathlib installed:

```sh
lake build +P.Roth.P.PositivityClassificationAssembly
mkdir -p .lake/build/lib/lean/SkolemPositivity
lake env lean -DautoImplicit=false -DrelaxedAutoImplicit=false -DmaxSynthPendingDepth=3 \
  -o .lake/build/lib/lean/SkolemPositivity/ClassificationAssembly.olean \
  SkolemPositivity/ClassificationAssembly.lean
lake env lean -DautoImplicit=false -DrelaxedAutoImplicit=false -DmaxSynthPendingDepth=3 \
  SkolemPositivity/CheckClassificationAssembly.lean
```
