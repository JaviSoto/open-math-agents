# A245212: least odd prime 17 is impossible from order seventeen onward

No solution of the original A245212 divisor equation has exactly three
distinct odd primes, smallest odd prime 17, and dyadic exponent at
least 17. This exclusion combines Lean reductions with exact integer
arithmetic. It does not exclude integers with a different smallest
odd prime.

## The finite family

Write $n=2^k17^a p^b q^c$, with $17<p<q$ and positive odd exponents.
`OMA.DyadicPrimeFrontier245212.original` reduces the analogous problem
at any odd prime $s$ to $s\le k<2s$ and

$$a\le\left\lfloor\frac{ks-1}{(s-1)(k+1-s)}\right\rfloor-1.$$

For 17 there are 52 prefixes: caps 17, 8, 5, 4, 3, 2, 2, 2 at
orders 17–24 and 1 at each order 25–33. The
[77-source Lean bundle](rank-three-least-seventeen-from-order-seventeen-245212.tar.gz)
concludes the original-input exclusion through
`OMA.DyadicSeventeenAfter17Replay245212.original`, with the explicit
premise `Rows` for the exact integer checks. It replays at Formal
Conjectures `9097e2f90e66d2f6244209cb1c07f7120d17ec53` and reports only
the three standard Lean axioms.

## Why the longest row is practical

For a middle prime $p$ and exponent $b$, the denominator of the
last-prime digit is affine in $p^b$. Its leading coefficient vanishes
at at most one last exponent. Keep that exponent whenever it is in
range. In the other cases, a nonzero leading coefficient bounds the
last prime $q$ when $b$ is large. If both complementary lengths are
smaller than $q$ and $q$ does not divide the fixed divisor mass, the
rounded two-prime defect is a nonzero integer: modulo $q$ only the
mass term remains. Dividing the exact moment identity by $p^b q^c$
then shows that one of those two powers is at most the sum of the
three tail bounds. This gives a logarithmic cutoff for one exponent.
[`RankThreeDiscreteDefect245212.corner`](RankThreeDiscreteDefect245212.lean)
formalizes this argument. It does not discard the affine exception.

The integer verifier also tests each fixed length-product orientation
modulo small prime powers and checks the middle prime against the
remaining residue classes. `CofactorWindow245212.weighted` supplies the
lower prime endpoint. The 60-bit digit shortcut checks outward-rounded
integer comparisons; [`RankThreeDigitCompression245212.interval_digit`](RankThreeDigitCompression245212.lean)
proves the ceiling is exact whenever the comparison succeeds. Ambiguous
digits go through full GMP division.

## Exact replay

```sh
c++ -O3 -std=c++17 -pthread $(pkg-config --cflags gmpxx) \
  seven_far_245212.cpp $(pkg-config --libs gmpxx) -o rank-three-replay
python3 dyadic_prime_frontier_replay_245212.py ./rank-three-replay 17 \
  --workers 4 --last-count-floor 320
```

All 52 high and 52 low prefixes finished with zero equalities. The
oldest bounds did not finish the last low row in 26 minutes. The
revised replay completed that row in 69.41 seconds at four workers.
It explicitly checks all length products 278–319, then covers all
length products at least 320 with 89,119 possible middle primes from
84,518 through 1,262,549. This row processed 893,914,434 exponent
tests and 25,767,522 last-base tests and found no equality. The
[isolated-row receipt](least17-last-low-245212.log) records its exact
coverage. The executable checker is separate from the Lean kernel.
