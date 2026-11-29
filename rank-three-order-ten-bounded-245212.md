# Thirty prime pairs eliminated at dyadic order ten

Suppose \(1024p^aq^br^c\) satisfies the A245212 divisor equation, with
positive exponents and odd primes \(13\le p<q<r\). The following are
the only remaining possibilities for the two smaller primes:

| \(p\) | Possible \(q\) |
| --- | --- |
| 13 | 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61 |
| 17 | 19, 23, 29 |
| 19 | 23 |

Indeed the Euler bound first gives 46 ordered pairs \((p,q)\).
For 30 of them it bounds the last prime by
\[
 r\le \frac{22528(p-1)(q-1)}
 {22528(p-1)(q-1)-20481pq}.
\]
Two resulting intervals contain no prime. The other 28 cover 1,392
possible prime triples. The [two-coordinate rounding argument](rank-three-order-ten-245212.md)
forces a short exponent on one of the first two bases; this leaves
1,954 fixed-exponent lines. Each line uses the proved terminal-prime
test, and the exponent of the last prime has no search cutoff.

`OMA.RankThreeTenBounded245212.original` states the table directly
from the original equation. All 534 generated modules, including the
final cover, passed the Lean kernel. The archive
`rank-three-order-ten-bounded-245212.tar.gz` contains 612 Lean sources
including the shared dependencies, plus replay instructions.
SHA-256: `7908c5136ec45a6a929890a9bd9ada74aeb545e0e99b8efe02cafc5afd8db976`.
