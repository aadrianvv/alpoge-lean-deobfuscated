# Why does the public Skolem formula bound both cutoffs?

**Original mathematics:** Alpöge, Anonymous and Claude, project 03.

The internal zero analysis attaches a level cutoff to every smaller order.
The published formula replaces that list of cutoffs by one cap computed
at the full order $N$. This passage proves that the replacement is large
enough, without redoing the number-field estimates that make the cutoffs
valid.

For a smaller order $j\le N$, the two coefficient sums run over
$0\le n\le j$ and $0\le d\le j!$. At every entry the tower coefficient
is at most $A(N,N,N!)$, and the cubic coefficient is at most $2(N!)^3$.
A single rectangular-sum lemma bounds both budgets: pay for the side lengths
of the full rectangle and its largest entry. The period and coefficient-size
factor also grow with the order. The resulting full-order level cap is
exactly the $T$ in the published formula.

The periodicity cutoff pays for $N+1$ order terms, with one extra class index
inside each term. The first-zero cutoff then pays for **one more period**.
The same numerical comparison bounds both by the exact published
`skolemExplicit`. This is a comparison of natural numbers. The proof does
not assert that any zero exists, reprove periodicity, or claim that either of
the chosen arithmetic coefficients is valid.

## Source and replay

- [P.M40951:26–49](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-03/src/P/M40951.lean#L26-L49):
  the existing period, coefficient budgets and the two internal cutoffs.
- [P.M74068:8–14](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-03/src/P/M74068.lean#L8-L14) (`w490258`) and
  [18–63](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-03/src/P/M74068.lean#L18-L63): the published formula and its
  elementary monotonicity inputs.
- [P.M74068:65–111](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-03/src/P/M74068.lean#L65-L111) (`w867032`, `w023039`,
  `w954646`, `w425465`): the two budgets, the level cap and the padded
  search cutoff. [P.M44661:8–11](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-03/src/P/M44661.lean#L8-L11) takes the
  numerical corollary for the strict periodicity threshold.
- [P.M15024:36](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-03/src/P/M15024.lean#L36) and
  [P.M83133:9](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-03/src/P/M83133.lean#L9): only the values of the tower and
  cubic coefficients. Their validity theorems are not called here.

```sh
python3 scripts/check_examples.py Notes/ExplicitSkolemTowerCutoff --plan
lake env python3 scripts/check_examples.py Notes/ExplicitSkolemTowerCutoff
```

[Check.lean](Check.lean) checks both output types, axioms, and actual dependence
on the new rectangle and level arguments. Its import set does not include
the original explicit theorem or the large subspace proof. The original
numeric declarations can be compared separately by replaying the
authenticated reversible Edition passages over the same shared constants.
