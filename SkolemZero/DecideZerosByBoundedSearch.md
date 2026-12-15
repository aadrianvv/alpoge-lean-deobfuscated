# Decide recurrence zeros by searching through the bound

This passage adapts
[project-03 P.M29899, lines 12–120](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-03/src/P/M29899.lean#L12-L120).
It assumes a computable term evaluator and a computable, valid bound on a
first zero. It gives a decision for whether a zero exists, not a way to
prove that bound or a description of all zero indices.

The height is the largest absolute integer entry in the coefficient and
initial lists, defaulting to zero. This also bounds each padded initial
entry. The search tests the closed interval [0, B], so it tests index
zero even if B = 0 and it keeps a zero at index B. For example, coefficients
[0] and initial terms [1] give 1, 0, 0, …; the scan through 0 returns false,
and the scan through 1 returns true.

The code first proves the scan's finite correctness without assuming any
first-zero bound. The final theorem uses the bound's validity to show that
an arbitrary zero has a witness in the finite window.

| Archive declaration and lines | Reading declaration | Teaching declaration |
| --- | --- | --- |
| `w258589`, 12–17 | `natAbs_eq_encode_succ_div_two` | `integerMagnitudeFromCode` |
| `w588433`, 19–22 | `primrec_natAbs2` | `primitiveMagnitudeOfPrimitiveFunction` |
| `w015514`, 24–25 | `recurrenceInputHeight` | `recurrenceAbsoluteHeight` |
| `w724026`, 27–31 | `primrec_recurrence_input_height` | `recurrenceAbsoluteHeightPrimrec` |
| `w959293`, 33–41 | `nat_abs_le_fold_max_of_mem` | `entryMagnitudeLeListMaximum` |
| `w502072`, 43–46 | `abs_le_input_height_of_mem` | `absoluteEntryLeInputHeight` |
| `w744323`, 48–50 | `abs_coeff_le_input_height` | `coefficientLeInputHeight` |
| `w344494`, 52–58 | `abs_initial_le_input_height` | `paddedInitialValueLeInputHeight` |
| `w473443`, 60–62 | `hasZeroThrough` | `zeroSeenThrough` |
| `w999818`, 64–79 | `has_zero_through_iff` | `zeroSeenThroughIff` |
| `w618116`, 81–84 | `computable_decide_int_eq_zero` | `computableIntegerZeroTest` |
| `w319552`, 86–104 | `computable_has_zero_through` | `computableZeroSeenThrough` |
| `w569129`, 106–120 | `skolem_decidable_of_computable_bound` | `decideSkolemZerosByBoundedSearch` |

The [shared decision interface](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-03/src/P/M75280.lean#L136-L137)
is unchanged. [P.M85133, line 53](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-03/src/P/M85133.lean#L46-L53)
uses this exact interface in the bounded-decision reduction. The later
[P.M59839 specialization, line 34](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-03/src/P/M59839.lean#L32-L38)
supplies the evaluator and validated bound. With the merged evaluator, that call is

```lean
SkolemZeroTeaching.decideSkolemZerosByBoundedSearch
  SkolemZeroTeaching.computePaddedRecurrenceTerms bound boundComputable boundValid
```

[Removing a trailing zero coefficient](README.md) is used earlier in the proof
of a valid bound. [Describing all zeros](DescribePeriodicZeros.md) is a
separate reduction from a periodic tail; neither that theorem nor a
periodicity proof is needed for the search to decide existence.

## Replay

From the repository root with its pinned Lean toolchain and Mathlib:

```sh
python3 scripts/check_examples.py SkolemZero --plan
lake env python3 scripts/check_examples.py SkolemZero
```

The original comparison target for this passage is
`+P.Roth.S.SkolemDecidabilityByBoundedSearch`. Its eleven-module Edition
definition closure does not include the Skolem entry point. The checker
compares the shared predicates, the full types of all thirteen
declarations, and the values of the absolute-height and Boolean-scan
definitions. It checks endpoint examples and the call into the merged
evaluator, and rejects nonstandard axioms and any transitive dependency on
a declaration from the
[original proof module](../Edition/P/Roth/S/SkolemDecidabilityByBoundedSearch.lean).

The [pinned Lean 4.34.1 replay](https://github.com/aadrianvv/alpoge-lean-deobfuscated/actions/runs/49512634033) passed exact comparisons, standard axioms only, and the proof dependency audit.
