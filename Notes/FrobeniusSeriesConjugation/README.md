# Why is the Frobenius logarithmic series constant on conjugacy classes?

Two finite reindexings do the work.

1. **Transport prime witnesses.** Away from the discriminant, the
   Frobenius share of $c$ counts primes above $p$ where $c$ is an arithmetic
   Frobenius, divided by the number of primes above $p$. A Galois element
   $\tau$ permutes the primes above $p$, and carries such a witness for
   $c$ to a witness for $\tau c\tau^{-1}$. The denominator is unchanged.
   At the excluded inputs the definition already returns zero.
2. **Transport power solutions.** In the $(p,j)$ series term for $\sigma$,
   the inner sum counts the shares of $c$ with $c^j=\sigma$. Reindex the
   whole Galois group by the conjugation automorphism. It transports the
   power condition, and the previous step leaves every share unchanged.
   The remaining factors depend on $p,j,s$ only. The series are therefore
   equal term by term.

The second result gives exactly the chosen-class invariance supplied to
the inversion at [P.M78042:322–325](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-zeros/src/P/M78042.lean#L322-L325).
It does not prove convergence or analytic continuation, and it does not
prove the class-function inversion or any later zero statement. No extra
half-plane condition is needed for the termwise equality of the series
as defined in Lean.

## Sources and replay

| Original project-zeros declaration | Reversible Edition | This chapter |
| --- | --- | --- |
| [P.M88876:14–32, `w139192`](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-zeros/src/P/M88876.lean#L14-L32) | [20–38, `frobeniusShare_conj`](../../Edition/P/Zeta/F/FrobeniusShareConjugationInvariance.lean#L20-L38) | `frobeniusShareInvariantByTransport` |
| [P.M55677:141–162, `w889552`](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-zeros/src/P/M55677.lean#L141-L162) | [147–168, `frobeniusLogSeries_conj_invariant`](../../Edition/P/Zeta/R/RamifiedCorrectionForFrobeniusSeries.lean#L147-L168) | `frobeniusLogSeriesInvariantByReindexing` |

These are adapted from the original Alpöge–Anonymous–Claude proof.
The Frobenius share and the series keep the original definitions
([P.M29208:50–55](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-zeros/src/P/M29208.lean#L50-L55),
[P.M98670:16–19](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-zeros/src/P/M98670.lean#L16-L19),
[P.M82919:77–78](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-zeros/src/P/M82919.lean#L77-L78)).
The reading proof isolates the prime equivalence and applies the group
automorphism on all summation indices, rather than rebuilding the
inverse maps on the filtered sets.

[Check.lean](Check.lean) compares the full theorem types, checks the
source and teaching module origins and standard axioms, and requires
the two named transports without using either original proof module.

~~~sh
python3 scripts/check_examples.py Notes/FrobeniusSeriesConjugation --plan
lake env python3 scripts/check_examples.py Notes/FrobeniusSeriesConjugation
~~~
