# Checking the order-ten divisor equation in Lean

The [order-ten calculation](rank-three-order-ten-exclusion-245212.md) reduced the only remaining least prime, eleven, to a finite search and checked it with two exact GMP programs. The proof here keeps the original equation throughout and subdivides the search until each part can be checked by Lean's kernel.

Write the candidate as `1024 · 11^a · q^b · r^d`, with `11 < q < r` prime and `a,b,d > 0`. The earlier proof gives `a ≤ 219`, `q ≤ min(6845,Q_a)`, `b ≤ 158`, and `d ≤ min(388,a+b+11)`. No upper bound on the last prime is assumed.

For a prime power define the normalized divisor moments

$$
X(p,e)=\frac{\sum_{j=0}^e(j+1)p^j}{(e+1)p^e},
\qquad
Y(p,e)=\frac{\sum_{j=0}^e p^j}{(e+1)p^e}.
$$

The original equality implies

$$
U X(r,d)+V Y(r,d)=22528,\quad
U=20481 X(11,a) X(q,b),\quad V=2047 Y(11,a) Y(q,b).
$$

On each rectangle in `(q,b,d)`, Lean computes outward bounds for `U,V` with denominator a power of two. Because `X(r,d) ≥ 1` and `Y(r,d) ≥ 1/(d+1)`, some rectangles already exceed 22528. At the opposite end, `(r−1)X(r,d) ≤ r` and `(r−1)(d+1)Y(r,d) ≤ r` give an upper bound on `r` whenever the resulting denominator is positive. If this is at most the smallest allowed middle prime, the rectangle contains no solution.

For the remaining rectangles the proof tries rounding one or both middle factors. In the rounded comparison the denominator cost of a retained prime is `(p−1)²`; if it is kept exact, the cost is `p^e`. A positive integer gap and the sign of the changes on restoring the factors exclude entire rectangles. The last prime may be kept exact, retained in this comparison, or discarded; the rule checks that an available choice works for *every* allowed last prime and exponent. Where neither moment bounds nor rounding suffice, the previously proved digit formula checks the shorter of the last-prime and last-exponent intervals.

| Leaves in the proof trees | Count |
| --- | ---: |
| Rounded-factor comparison | 48,371 |
| Lower moment already too large | 17,263 |
| Upper bound on last prime already too small | 1,566 |
| Exact last-digit checks | 20,543 |

The 219 trees have 175,267 rectangles in total. Splits across gaps between successive primes include a primality check on each skipped integer. The Python generator chooses the subdivisions; the theorem for each rectangle uses only the arithmetic bounds and kernel-checked finite decisions. The GMP programs are not proof inputs.

All 219 individual proofs and their join passed the pinned Lean kernel. The individual rows took 2,626 worker-seconds in aggregate; the median was 8.42 seconds, and the slowest took 37.47 seconds. The first and last row receipts were 15 minutes apart on the test Mac. The joined coverage theorem uses propositional extensionality, classical choice, and quotient soundness.

## Reproduce

The self-contained least-eleven archive is `rank-three-order-ten-eleven-kernel-245212.tar.gz` (381 Lean files). Extract it and follow its `README.txt` in the pinned Formal Conjectures checkout (`9097e2f90e66d2f6244209cb1c07f7120d17ec53`). The entry point is `OMA.RankThreeTenElevenKernel245212.original`; its hypotheses are the prime ordering and positivity above. The file's SHA-256 is `a4ebae3fc1ddc51a0503719909a4dae770d35cbbaf5ede7a4794fdd371303af3`.
