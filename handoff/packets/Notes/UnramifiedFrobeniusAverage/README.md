# Why do unramified Frobenius shares give the same average as the primes?

Fix a rational prime $p$ not dividing the discriminant of the Galois number
field $M$. A prime $Q$ above $p$ has an arithmetic Frobenius lift $\sigma_Q$.
The two arguments answer different questions: **which element acts by the
required power at $Q$**, and **how often each element occurs as $Q$ varies**.

## Why the power is unique

Write $q_Q$ for reduction modulo $Q$. Iterating the defining rule gives
$q_Q(\sigma_Q^j y)=q_Q(y)^{p^j}$. If $g$ acts by that same power, set
$a=g(\sigma_Q^j)^{-1}$. Evaluating the equality of residue actions at
$(\sigma_Q^j)^{-1}y$ gives $q_Q(ay)=q_Q(y)$. Thus $a\sigma_Q$ and
$\sigma_Q$ are both lifts of the *one-step* Frobenius. The unramified
uniqueness theorem makes their actions on the ring of integers equal.
Fraction-ring extensionality makes $a$ the identity on the whole field,
so $g=\sigma_Q^j$.

The proof retains the original Galois and unramifiedness hypotheses;
the uniqueness theorem allows $j=0$.

## Count the labels, not their powers

Let $S$ be the primes above $p$. The proof builds the equivalence
$Q\mapsto(Q,\sigma_Q^j)$ from $S$ to the original set of Frobenius pairs;
its inverse forgets the second coordinate. Thus both the numerator and
the cardinality in the average are indexed by the same set $S$.
Partition $S$ by the **original** label $\sigma_Q=c$:

$$
\frac{\sum_{Q\in S}\varphi(\sigma_Q^j)}{|S|}
=\sum_c \frac{|\{Q\in S:\sigma_Q=c\}|}{|S|}\,\varphi(c^j).
$$

The fractions on the right are the actual Frobenius shares. Two different
labels can give the same $j$-th power; no injectivity of $c\mapsto c^j$ is
used. The original average statement still requires $1\le j$ and allows
any function $\varphi$ on the Galois group.

This is the local, unramified calculation used at
[P.M55677:61–64](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-zeros/src/P/M55677.lean#L61-L64).
It does not prove the half-plane convergence, the ramified correction, or
conjugation invariance.

## Source and replay

From project-zeros of Alpöge, Anonymous and Claude:

| Original span | Readable theorem in [Proof.lean](Proof.lean) |
| --- | --- |
| [P.M81477:16–70](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-zeros/src/P/M81477.lean#L16-L70), `w202933` | `frobeniusPowerUnique` |
| [P.M98702:16–77](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-zeros/src/P/M98702.lean#L16-L77), `w070535` | `shareWeightedPowerAverage` |

The [power](https://github.com/1337isnot1337/alpoge-lean-deobfuscated/blob/efefbbd2a8412928ebe6e649964f1e05a4f5bcb9/Edition/P/Zeta/U/UnramifiedFrobeniusPowerUniqueness.lean#L22-L77) and
[average](https://github.com/1337isnot1337/alpoge-lean-deobfuscated/blob/efefbbd2a8412928ebe6e649964f1e05a4f5bcb9/Edition/P/Zeta/U/UnramifiedFrobeniusShareAverageIdentity.lean#L22-L83)
modules are original comparators, not inputs to the teaching proof.
The proof retains the earlier existence of arithmetic Frobenius, the
rational norm facts, and the original pair and share definitions.
[Check.lean](Check.lean) compares the full types and checks the origins,
axioms, and proof inputs, including use of the newly proved uniqueness.

```sh
lake env python3 scripts/check_examples.py Notes/UnramifiedFrobeniusAverage
```
