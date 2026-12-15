# Two translates in a root-free block

Project 05 [P.M10137](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-05/src/P/M10137.lean#L13-L110) takes a conditional
Mahler bound and rules out a full run of powerful values, even when the
run hypothesis allows zero values. Its conclusion is exactly the original
alias [w060590](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-05/src/P/M89310.lean#L67):

```lean
∀ G G', Lift G G' → RestrictedValueMahlerBound G → PrimitivePowerfulValueObstruction G'
```

The Mahler bound is a hypothesis, not a result of this note. With
$B=G(r)$, it controls primitive integer polynomials of degree at most $r$
whose relevant values are **nonzero** and powerful away from the specified
integer. The obstruction concerns a primitive polynomial $p$ of
**positive** degree at most $r$, with nonzero discriminant and with
$0\ne c\mid r!$. It forbids every value $p(i)$ with $i<G'(r)$ from being
either zero or powerful away from $c\,\mathrm{lc}(p)\operatorname{disc}(p)$.
Here powerful away from $D$ means that a prime dividing the value but not
$D$ divides the value at least twice.

1. Make $\deg p+1$ disjoint blocks of length $L=3B+1$. If all the blocks
   contained a zero, picking one from each would give more distinct
   integer roots than the degree permits. The teaching proof uses the
   order of the blocks to prove that the chosen roots are distinct.
2. In a root-free block, choose two starting points $t$ and $t+2B+1$.
   Each starts a window of $B$ values inside that same block: in the
   second window, the offsets range from $2B+1$ to at most $3B$.
   Translating $p$ by an integer keeps its degree, leading coefficient,
   discriminant and primitivity, so the Mahler bound applies to each
   translate. Root-freeness is what removes the zero option.
3. Choose one complex root $z$ of the original polynomial. Translation
   shifts that same root to $z-t$ and $z-(t+2B+1)$. Each norm is at most
   $B$. The triangle inequality would put the two centers at distance
   at most $2B$, but their distance is $2B+1$.

**Reading the cutoff.** The block argument uses only
$(r+1)(3G(r)+1)$ indices. The source's arithmetic puts that number
below or equal to $G^{\circ5}(r)$ before using the 99-iterate lift.
The private block proof takes exactly that raw prefix and does not use a
growth lift. The original `Lift G G'` remains in the public theorem, which
only uses it to restrict the run to the prefix. There is no separately
exported cutoff theorem or square-run assembly here.

## Exact source map

The Edition declarations are in `ArithmeticResults.HomogeneousMap`.
`PowerfulObstructionFromMahler` is the [retained alias](../../Edition/P/Consequences/P/PowerfulValuesAndPolynomialRigidity.lean#L67-L72).
The discriminant-translation result P.M73014 stays an input.

| Archive project 05 | Edition | Teaching |
| --- | --- | --- |
| [P.M10137:13–33](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-05/src/P/M10137.lean#L13-L33), `w706148` | [19–39](../../Edition/P/Consequences/R/RootFreeBlocksAndPolynomialTranslation.lean#L19-L39) | `findRootFreeBlock` |
| [P.M10137:35–40](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-05/src/P/M10137.lean#L35-L40), `w801303` | [41–46](../../Edition/P/Consequences/R/RootFreeBlocksAndPolynomialTranslation.lean#L41-L46) | `primitiveAfterShift` |
| [P.M10137:42–50](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-05/src/P/M10137.lean#L42-L50), `w713065` | [48–56](../../Edition/P/Consequences/R/RootFreeBlocksAndPolynomialTranslation.lean#L48-L56) | `rootNormLeMahler` |
| [P.M10137:52–61](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-05/src/P/M10137.lean#L52-L61), `w158286` | [58–67](../../Edition/P/Consequences/R/RootFreeBlocksAndPolynomialTranslation.lean#L58-L67) | `blockBudgetFitsLift` |
| [P.M10137:63–110](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-05/src/P/M10137.lean#L63-L110), `w717922` | [69–116](../../Edition/P/Consequences/R/RootFreeBlocksAndPolynomialTranslation.lean#L69-L116) | internal `rawPrefixObstruction`; public `primitivePowerfulObstructionFromMahler` |

[Check.lean](Check.lean) compares all five types and binder modes,
checks the standard axioms and actual proof inputs, and rejects
dependencies on the original proof module. It also checks the exact
interface of the private prefix proof and that it does not depend on
the growth-lift budget.

```sh
python3 scripts/check_examples.py Notes/RootFreeMahler --plan
lake env python3 scripts/check_examples.py Notes/RootFreeMahler --record
python3 scripts/check.py
```
