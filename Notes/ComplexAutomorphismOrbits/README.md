# Why a finite orbit forces membership in the embedded algebraic closure

Fix an embedding $\iota:\overline F\to\mathbb C$. If the images of $z$
under all complex field automorphisms fixing $\iota(\overline F)$ fit
in a finite set, then $z$ already lies in $\iota(\overline F)$.
These are field automorphisms; no continuity is asserted.

1. **Transport a polynomial substitution.** For algebraically independent
   parameters $a$ over a subfield $E$, evaluation identifies their rational
   function field with the field $E(a)$. Transport a polynomial
   automorphism $\tau$ through that identification. If the transported
   automorphism extends to $\sigma$ on $\mathbb C$, its action on
   polynomial values is

   $$
   \sigma(\operatorname{ev}_{a}P)=\operatorname{ev}_{a}(\tau(P)).
   $$

2. **Extend an automorphism of the coefficients.** Choose a transcendence
   basis of $\mathbb C/E$ and apply the coefficient automorphism, leaving
   the basis variables unchanged. Over the resulting rational function
   field, $\mathbb C$ is an algebraic closure, so the automorphism extends.
   Evaluating the displayed identity on constant polynomials recovers
   the given action on $E$.
3. **Translate a transcendental element.** If $z\notin\iota(\overline F)$,
   it is transcendental over that algebraically closed subfield. Use $z$
   as the single parameter and $T\mapsto T+n$, with inverse $T\mapsto T-n$,
   as the polynomial automorphism. The same identity says that constants
   are fixed and $\sigma_n(z)=z+n$. The affine formula acts on the
   polynomial variable; it does not mean that $\sigma_n$ is translation
   on all of $\mathbb C$. The distinct values $z,z+1,z+2,\ldots$ contradict
   the finite orbit bound.

## Source and replay

Original mathematics by Alpöge, Anonymous, and Claude.
[Project-04 P.M77491](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M77491.lean)
is byte-identical in projects 06, 07, and 08.
[Reading edition](../../Edition/P/Consequences/C/ComplexAutomorphismsAndFiniteOrbits.lean):

| Teaching declaration | Archive lines and original name | Reading edition lines |
| --- | --- | --- |
| `subfieldAutomorphismExtends` | 24–36, `w039781` | 29–41 |
| `embeddedAlgebraicClosureAutomorphismExtends` | 38–46, `w564603` | 43–51 |
| `finiteOrbitLiesInEmbeddedAlgebraicClosure` | 58–87, `w310009` | 63–92 |

The [modular-data argument at P.M75244:246–255](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M75244.lean#L246-L255)
uses the finite-orbit criterion twice. The surrounding modular-data
construction is not part of this example.

The proof imports only Mathlib. The checker compares the three exact
public types and binder modes after loading the reading edition, checks
the proof steps and standard axioms, and rejects dependence on the
original proof module.

```sh
lake env python3 scripts/check_examples.py Notes/ComplexAutomorphismOrbits
```
