# Why an inertia fibre gives one Hecke value

Fix a prime $v$ of $\mathcal O_K$ and a prime $Q$ above it in
$\mathcal O_L$. If $\sigma$ is an arithmetic Frobenius lift at $Q$,
then $\sigma^j$ induces the $q^j$-power map on the residue ring,
where $q=\#(\mathcal O_K/v)$. The lifts inducing this same map
form the orbit under left multiplication by inertia

$$
\{g:(Q,g)\text{ is a Frobenius power pair}}
  = I_Q\sigma^j,qquad
h\longmapsto h\sigma^j.
$$

In fact $g(\sigma^j)^{-1}\in I_Q$ for any compatible lift $g$,
and left multiplication by an inertia element preserves its action
on the residue ring. This gives a two-sided equivalence between the
finite prime fibre and inertia, not just a map into it.

- If $\psi$ is trivial on $I_Q$, every element of the fibre has
  character value $\psi(\sigma)^j=c(v)^j$ by the finite-prime
  realization hypothesis.
- Otherwise choose $h\in I_Q$ with $\psi(h)\ne1$. Left translation
  permutes $I_Q$, and the inertia-character sum satisfies

  $$
    S=\sum_{k\in I_Q}\psi(hk)=\psi(h)S,
    \qquad S=\sum_{k\in I_Q}\psi(k).
  $$

  So $S=0$. Multiplying by $\psi(\sigma)^j$ leaves the coset sum zero.
  The fibre average is therefore zero, which equals $c(v)^j$ because
  $c(v)=0$ and $j\ge1$. The positive-power condition matters here.

The proof uses the inertia equivalence to reindex the nontrivial
fibre, and then sums the fibres and divides by the nonzero number of
Frobenius power pairs. It assumes the original Hecke-character
realization; it does not construct that character.

## Source and replay

These are readable proofs of the Alpöge–Anonymous–Claude results in
project-zeros
[`P.M56586:17–121`](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-zeros/src/P/M56586.lean#L17-L121).
The [Reading Edition](../../Edition/P/Zeta/F/FrobeniusPairsAndHeckeCharacterAverages.lean)
spans are:

| Role | Original declaration and lines | Reading Edition lines |
| --- | --- | --- |
| Iterate the Frobenius congruence | `w714757`, 17–27 | 23–33 |
| The powered lift is in the fibre | `w539675`, 29–34 | 35–40 |
| Two compatible lifts differ by inertia | `v098782`, 36–40 | 42–46 |
| Left inertia translation preserves compatibility | `v681293`, 42–47 | 48–53 |
| The average is the corresponding Hecke coefficient power | `w845956`, 51–121 | 57–127 |

The finite ramified correction uses the last equality at
[`P.M55677:109–117`](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-zeros/src/P/M55677.lean#L109-L117).
This chapter does not evaluate that correction or the unramified series.

The replay compares all five full theorem types against the Reading
Edition and checks the axioms, the actual inertia-coset and cancellation
steps, and independence from the source proof module.

```sh
lake env python3 scripts/check_examples.py Notes/InertiaFrobeniusAverage
```
