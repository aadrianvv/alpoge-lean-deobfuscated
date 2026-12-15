# Why representation characters pass a positive-type test

A function $\theta$ on a finite group is of positive type here if, for every
$\varphi:G\to\mathbb C$, the real part of

$$
\sum_{\sigma\in G}\theta(\sigma)
      \sum_{\tau\in G}\varphi(\sigma\tau)\overline{\varphi(\tau)}
$$

is nonnegative. The theorem replaces the inner correlation sum by the trace
character $\chi_\rho(\sigma)$ of any finite-dimensional complex representation.
It does not assume the representation matrices are unitary or that $\theta$
is a class function.

1. **Keep the identity summand.** Write $M(g)$ for the representation matrix
   in any basis. In $P=\sum_g M(g)M(g)^*$, the identity contributes $I$.
   Every other summand is positive semidefinite, so $P$ is positive definite
   without proving each $M(g)$ invertible separately.
2. **Turn the trace into correlations.** Decompose the positive semidefinite
   inverse as $P^{-1}=\sum_k v_kv_k^*$. Put
   $\varphi_{k,j}(g)=(v_k^*M(g))_j$. Inserting $PP^{-1}=I$ into
   $\operatorname{tr}(M(\sigma))$ and summing the row coordinates gives
   $\chi_\rho(\sigma)=\sum_{k,j,\tau}\varphi_{k,j}(\sigma\tau)
   \overline{\varphi_{k,j}(\tau)}$.
3. **Apply the scalar test to each pair of indices.** The trace formula has a
   single finite index $(k,j)$ in Lean. Interchanging its sum with the group
   sum reduces the conclusion to a sum of the given nonnegative real parts.

For the two-element group $\{1,s\}$, the tests
$\varphi(1)=1$ and $\varphi(s)=\pm1$ give
$\operatorname{Re}(\theta(1)\pm\theta(s))\geq0$. These are the pairings
with the trivial and sign characters, respectively.

The source is the Alpöge–Anonymous–Claude proof in project-zeros
[`P.M33210`](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-zeros/src/P/M33210.lean).
The positive-type condition and the target proposition are retained from
`P.M41277`. The positivity theorem supplies the second of eight character
inputs in [`P.M58902`](../../Edition/P/Zeta/G/GroupInputBundle.lean#L26-L27) (archive lines 21–22); the
other seven inputs and the later analytic arguments are not part of this example.

## Source and replay

[Reading edition](../../Edition/P/Zeta/C/CharacterPairingPositivity.lean):

| Teaching declaration | Archive lines and original name | Reading edition lines |
| --- | --- | --- |
| `trace_mul_outerProduct` | 17–23, `w997435` | 23–29 |
| `rowCorrelation_eq_gram` | 25–35, `w903981` | 31–41 |
| `characterPairing_nonnegative` | 40–85, `w081724` | 46–91 |

The checker compares all three original types, including binder visibility.
It checks standard axioms and named proof inputs, then traces dependencies
to ensure the translated proofs do not use the original proof module.

```sh
lake env python3 scripts/check_examples.py Notes/CharacterPairingPositivity
```
