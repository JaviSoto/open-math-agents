# Cutting the long exponent rectangle in A245212

The earlier integer-defect bound shortened both exponent loops only when
their lengths were bounded by the middle prime. The proof only needs the
**last** prime to exceed those lengths. Near the upper Euler pole that
prime can be much larger than the middle prime.

For a factorization $h p^b q^c$, set $A=W(h)$ and $H=2h\tau(h)$.
If $b\ge K$ and

$$2LH(K+1)p\le(2L+1)A\big((K+1)p+K\big),$$

then any solution has $q>L$. This follows by using the last two terms
of $W(p^b)$ and the strict inequality
$(2q+1)W(hp^b)<2q\,(2hp^b\tau(hp^b))$.
Apply it with $L$ one more than the larger exponent bound. The previous
integer-defect proof then keeps only small exponents and the possible
zero of the affine denominator. The scanner still checks that exception.

**Measured replay.** At dyadic order and least odd prime 43, the upper
window for exponent 40 went from 1,679,122,026 to 2,004,476 last-exponent
tests; its 1,271 middle primes and 202,395 first exponents remained the
same. The revised full window took 0.33 seconds on one thread. Exponents
35–37 went from 7.48 to 0.09 seconds together on the same machine and
thread count. In another 45 paired windows, prime coverage, first
exponents, last-divisor candidates, and equalities all agreed.

The [Lean source archive](rank-three-last-prime-corner-245212.tar.gz)
checks `OMA.RankThreeLargeLastPrime245212.corner` without extra axioms.
The [GMP scanner](seven_far_245212.cpp) implements the guard and retains
the old path when the guard fails. Build it as in the
[least-17 replay](rank-three-least-seventeen-from-order-seventeen-245212.md)
and run `./rank-three-replay --dyadic-high 43 43 40 43 1` to reproduce the
four formerly expensive rows.
