# A245212: least odd prime 41 is impossible at dyadic order at least 41

There is no solution with exactly three distinct odd prime factors,
smallest odd prime 41, and exponent of 2 at least 41. The
[Lean reduction](rank-three-dyadic-prime-frontier-245212.tar.gz) gives
160 upper and 160 lower prefixes. The two [ordinary](least41-frontier-245212.log)
and [last-prefix](least41-last-low-245212.log) logs together check every one.

The last lower prefix uses fixed length products 1,641–1,800 and then
the combined middle-prime interval 2,822,401–63,144,637. The combined
interval has 3,532,413 primes and 76 last-divisor candidates; every
fixed or combined row has zero equalities. The last lower prefix took
9 minutes 8 seconds with four workers. The exact integer search is
separate from the Lean kernel.

The first two fixed products have coarse prime cutoffs above the unsigned
sieve limit; the verifier eliminates all their orientations by exact
residue tests before it constructs a sieve, as in the
[least-37 replay](rank-three-least-37-245212.md).

Build `seven_far_245212.cpp` with GMP as in the
[least-17 replay](rank-three-least-seventeen-from-order-seventeen-245212.md):

```sh
python3 dyadic_prime_frontier_replay_245212.py ./rank-three-replay 41 \
  --workers 4 --last-count-floor 1801
```
