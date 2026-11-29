# No rank-three A245212 equality at dyadic order ten

There is no positive integer with 2-adic order ten and exactly three
distinct odd prime factors satisfying the A245212 divisor equation. In
particular, a hypothetical rank-three exception not divisible by seven
is divisible by **2048**. The previous result gave 1024.

Write the integer as $1024p^a q^b r^d$, where $p<q<r$ are odd
primes and all three exponents are positive. The earlier rank-three
theorems exclude 3 and 5, and force dyadic order six whenever 7 divides
the integer. This leaves two cases.

**Least prime at least 13.** The Euler bound gives 46 pairs $(p,q)$;
30 admit a bound on the last prime. The [bounded-pair proof](rank-three-order-ten-bounded-245212.md)
settles these. Twelve more pairs follow by ruling out short exponent
rows and proving the weighted divisor sum already exceeds its target
when both exponents are long. The four remaining pairs are
$(13,59),(13,61),(17,29),(19,23)$.
For them the companion ordinary divisor moments damp changes to
the rounded weighted sum. Restoring either of the first two primes
gives $a,b\le175$ unless $q>31$ and $a<15$; those fourteen
rows use the unrestricted last-prime calculation instead. All four
pairs were then excluded in the Lean kernel. The proof allows arbitrary
last prime and exponent.

**Least prime 11.** First bound $a\le307$ and $q\le10{,}270$ using
the [actual distance to the Euler pole](rank-three-order-ten-local-envelope-245212.md).
Whenever $q-1\le7(a+1)(d+1)$, the ordinary moment of each companion,
times its exponent length, is at most $11/10$ throughout restoration.
The resulting strict change bounds
$$
 q^b\le[48\cdot22528\cdot100\,(a+1)(b+1)(q-1)^2(d+1)]^{10}.
$$

Cancelling $q^{20}$ and using $d\le a+b+11$ gives $b\le158$.
In the opposite case $d\le3$ and $q\ge14(a+1)$. Put
$h=1024\cdot11^a$, $A=W(h)$, $S=\sigma(h)$ and $H=2h\tau(h)$,
where $W(h)=\sum_{u\mid h}u\tau(u)$. Now $6[H(q-1)-Aq]\ge H$:
either $b\le79$, or $r\le1+12Q_a$ and the divisibility bound gives $b\le98$.
Substitution into the power bound for 11 leaves
$$
 a\le219,\qquad q\le\min(Q_a,6845),\qquad b\le158,\qquad
 d\le\min(a+b+11,388).
$$

Here $Q_a=\lfloor2HL/[(H-A)L-S]\rfloor$, with
$L=\max(4,\lfloor S/(H-A)\rfloor+1)$.

The last prime itself need not be bounded in advance. For each prefix
$m=hq^b$, now write $A=W(m)$, $S=\sigma(m)$, $H=2m\tau(m)$.
At a solution $D=(H-A)(d+1)-S>0$, and the last digit gives
$r=\lceil(Ad+S)/D\rceil$ and $r\mid A+S$. Thus the finite
calculation is exhaustive. The two independently written C++ programs
below use exact GMP integers, and both found **zero equalities**.

| Replay | Work | Elapsed on the test Mac |
| --- | --- | --- |
| Direct exponent-by-exponent, closed-form moments, sieve of Eratosthenes | 2,165,800,782 positive denominators | 38.50 s, 4 workers |
| Interval subdivision, recursive moments, trial primes | 418,032,178 odd residue tests; 224,568 divisibility hits | 18.49 s, 3 workers |

Both counted 98,219 choices $(a,q)$ with $q$ prime and 9,238,925 prefixes
with $H>A$. The direct program compares the original undivided
moment identity on each remaining candidate. The interval program
uses the monotonic fractional-linear last digit and independently
recovers the exponent for each candidate divisor.

## Verification and replay

The entire $p\ge13$ exclusion is a Lean theorem
(`OMA.RankThreeTenAboveEleven245212.original`). For $p=11$,
`OMA.RankThreeTenElevenBox245212.original` is a Lean proof of the
finite bounds, and the displayed numerical exhaustion was run in GMP.
Both Lean theorems use only the standard axioms. To replay the formal
parts, unpack the archives separately and follow the included README.

| File | SHA-256 |
| --- | --- |
| rank-three-order-ten-above-eleven-245212.tar.gz (1,137 Lean modules) | `b079e84ee548b55efd5f518d8999724d95790a25e469f95f9255e523b16f1a8e` |
| rank-three-order-ten-eleven-box-245212.tar.gz (131 Lean modules) | `32b6396ef1c6a4db0473344ec745ec4608f373b364e6c7b140c285f20bdcd591` |
| rank_three_ten_eleven_direct_245212.cpp | `7d2da0efb7c4aaa199fd38400423a9c859134030b2057f6b56938cb5385bc82a` |
| rank_three_ten_eleven_search_245212.cpp | `f2eee84e7c8da2443bb34c95d46b926e5429e679e1ff86fcc17abef7b5fdbb1f` |

Build commands are at the top of each C++ source. Run either executable
without arguments for a one-worker replay or pass the desired worker
count. Optional lower and upper exponents of 11 restrict the run to a
specified subinterval. Any equality found is printed and exits with
status 1.
