# Why a derivation vanishes through an unramified quotient

Suppose $D:T\to M$ is an $R$-derivation and $I$ is the ideal generated
by the specified relations. If each relation is killed by $D$ and also
acts as zero on $M$, then $D$ descends to an $R$-derivation
$T/I\to M$. If $T/I$ is formally unramified over $R$, the descended
derivation and hence $D$ are zero.

The two conditions on a relation do different work:

1. **Make the value independent of its representative.** Two lifts
   differ by an element of the kernel. Because $D$ vanishes there,
   evaluating it on either lift gives the same answer. A chosen lift
   need not preserve addition, scalar multiplication, or products.
   Check those laws using representatives and the original derivation.
2. **Make $M$ a quotient module.** The action of a scalar is independent
   of its lift only because the ideal annihilates $M$. The Leibniz rule
   propagates both conditions from the generators to the whole ideal:
   in $D(tr)=tD(r)+rD(t)$, the first term vanishes by the derivative
   condition, the second by the action condition.
3. **Use the universal differential.** The descended derivation factors
   through the module of Kähler differentials of $T/I$ over $R$. Formal
   unramifiedness makes this module zero.

For example, evaluation at $X=0$ makes $\mathbb Z$ a
$\mathbb Z[X]$-module on which $X$ acts as zero. But the derivation
$f\mapsto f'(0)$ does not descend to $\mathbb Z[X]/(X)$: it sends
$X$ to $1$. A trivial action is not the same as a zero derivative.

## Source and replay

Original mathematics by Alpöge, Anonymous, and Claude.
[Project-02 P.M72380](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-02/src/P/M72380.lean)
is in part 3. The [reading edition](../../Edition/P/SurfaceInequalities/D/DerivationsUnderEtaleAndUnramifiedMaps.lean) contains these four statements:

| Teaching declaration | Archive lines and original name | Reading edition lines |
| --- | --- | --- |
| `derivationVanishesOverUnramified` | 9–12, `w842595` | 15–18 |
| `descendDerivationAlongSurjection` | 40–60, `w660660` | 46–66 |
| `derivationAndActionVanishOnSpan` | 62–69, `w165437` | 68–75 |
| `derivationVanishesViaUnramifiedQuotient` | 71–80, `w163220` | 77–86 |

For the direct uses, see [node-ring base change](../../Edition/P/SurfaceInequalities/N/NodeRingBaseChange.lean#L44-L47)
(P.M23476:38–41) and [the standard node-ring proof](../../Edition/P/SurfaceInequalities/S/StandardNodeRingXYMinusB.lean#L123-L129)
(P.M35133:117–123). The example does not prove a node normal form, an
étale lifting statement, or the later application to surfaces.

The proof imports only Mathlib. The checker compares all four public
types with the actual reading-edition proofs, checks standard axioms
and named proof inputs, and rejects reuse of the original proof module.

```sh
lake env python3 scripts/check_examples.py Notes/UnramifiedQuotientDerivations
```
