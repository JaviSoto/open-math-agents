# Using separate first- and last-exponent cutoffs in A245212

The [wide corner bound](rank-three-last-prime-corner-245212.md) uses a
test at the first exponent $K$ to show the last prime exceeds both
exponent lengths. A fixed $K=32$ misses some rows near the Euler pole.
The new verifier solves the test directly. Set $R=(2L+1)A$ and
$D=(2LH-R)p$. The condition is $D(K+1)\le RK$. When $D\le0$ we use
$K=0$; otherwise, if $R>D$, we can use $K=\lceil D/(R-D)\rceil$.
The scanner rechecks the exact original inequality before applying it.

Once $b\ge\max(K,E)$, the last exponent need only be tested below $E$,
except for the same single affine-denominator exception as before.
There is no need to increase the last-exponent cutoff to $K$. The
[Lean packet](rank-three-adaptive-corner-245212.tar.gz) checks
`OMA.RankThreeLargeLastPrime245212.asymmetric_corner`, with standard axioms.

For least odd prime 53 at order 54, the high prefix with exponent 16
was still running after 18 minutes when it was replaced. The middle
prime 2311 has the original first-exponent cutoff 421,372, $K=432$,
and $E=75$. The replacement checked the entire prefix in **0.82 seconds**
using one CPU: 153 middle primes, 423,834 first exponents and zero
equalities. The existing order-43 test outputs and three complete lower
windows matched the prior verifier. At the new boundary, a direct
comparison scanned identical rows below $b=432$ and retained the
same exact divisor candidates and equality counts after the cut.

Build `seven_far_245212.cpp` as in the [least-17
replay](rank-three-least-seventeen-from-order-seventeen-245212.md), then run:

```sh
./rank-three-replay --dyadic-high 54 53 16 16 1
```
