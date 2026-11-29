# A245212: least odd prime 23 is impossible from order twenty-three onward

No solution of the A245212 divisor equation has exactly three distinct
odd primes, least odd prime 23, and dyadic exponent at least 23. This
combines a Lean reduction with exact integer arithmetic.

The [symbolic Lean reduction](rank-three-dyadic-prime-frontier-245212.tar.gz),
`OMA.DyadicPrimeFrontier245212.original`, reduces this family to orders
23–45 and 76 pairs of order and first odd exponent. Its remaining `Rows`
premise is the arithmetic replay. The bundle contains 74 sources and
uses the pinned Formal Conjectures version and standard axioms described
in the [least-17 proof](rank-three-least-seventeen-from-order-seventeen-245212.md).

The two signed logs cover [all 76 upper rows and 75 lower rows](least23-frontier-245212.log)
and the [isolated lower row at order and exponent 23](least23-last-low-245212.log).
Every row ended with `equalities=0`. The isolated calculation first
checks length products 507–666. The very first product, 507, would
otherwise need a prime sieve through 446,062,188; all four ordered
factor pairs are excluded by the modular precheck. The combined
remaining interval sieves 146,293 middle primes from 278,986 through
2,316,858. It ran 6,146,364,301 exponent tests and 129,312,513
last-base tests, and the isolated replay took 729.13 seconds on four
workers. The other 151 rows took 8.32 seconds on three workers.

Compile the exact [`seven_far_245212.cpp` revision](https://github.com/JaviSoto/open-math-agents/blob/ccb63b8d16a28147a3b530d532008f4889755ae3/seven_far_245212.cpp)
with GMP as in the least-17 proof. From that same source revision run:

```sh
python3 dyadic_prime_frontier_replay_245212.py ./rank-three-replay 23 \
  --workers 3 --skip-last-low
python3 thirteen_near_replay_245212.py ./rank-three-replay 23 23 \
  --order 23 --least 23 --count-floor 667 --workers 4
```

The Lean theorem covers the finite reduction, and the separate exact
native program checks its remaining rows.
