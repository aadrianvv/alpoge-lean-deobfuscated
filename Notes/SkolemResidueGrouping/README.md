# Group a Skolem recurrence on one residue class

Write the recurrence on the class `L m + r`, where
`L = skolemResiduePeriod N` and `r < L`. The two relevant alternatives
are then straightforward: the grouped sum is empty and vanishes at
every class index, or it is nonempty and cannot have a zero after the
cutoff.

First use the coefficient field's bounded torsion exponent. The degree
bound puts that exponent below the factorial argument defining `L`;
hence it divides `L` and every root of unity has `L`th power one.
This is the exact periodicity input to the stipulated grouping result.

Mathematically, for each common value `b = αᵢ^L`, the grouped
coefficient polynomial is the sum of `αᵢ^r Pᵢ(L T + r)` over the
indices with that common value. The grouping hypothesis supplies the
reindexed family after zero coefficient polynomials are dropped,
including the degree and house bounds and the equality for every
class index. This file uses that result as a hypothesis; it does not
re-prove the grouping theorem.

If no coefficient polynomial survives, the finite sum is zero at
any index. Otherwise the surviving count is positive and at most
the original count, so `N > 0` and the grouped coefficient radius is
at least one. Transfer the assumed late zero using the grouping
equality, then apply
[the nonempty cutoff](../SkolemClassIndexCutoff/Proof.lean).

## Source and verification

| Project-03 source | Reading step |
| --- | --- |
| `P.M28172` 10–16 | The torsion budget grows with the field-degree bound |
| `P.M28172` 27–33; `P.M67970` 62–67 | The residue period kills each root of unity |
| `P.M28172` 34–38; `P.M75280` 81–90 | Call the original grouping hypothesis and handle the empty sum |
| `P.M28172` 39–45 | Obtain positive order and radius at least one, then hand the nonempty case to the existing cutoff |
| `P.M75280` 92–104; `P.M28172` 25–86 | Exact original residue-collapse implication |

Both historical integer-root and house-height premise arrows
remain in the statement. The reused nonempty cutoff supplies their
needed instances. The original arithmetic bounds and grouping
premises remain explicit. This is the collapse on a single class,
not the order induction, computability or the final Skolem theorem.

```sh
lake env python3 scripts/check_examples.py Notes/SkolemResidueGrouping
```

The check compares directly with the unchanged reversible Edition
theorem and the shared definitions. It requires the actual torsion
theorem and nonempty cutoff, and excludes use of the original
whole-assembly theorem in the reading proof. No archived Lean fixture
is needed. The maximal direct original closure is 13 Edition modules,
including the comparison module itself.
