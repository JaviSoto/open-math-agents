# A245212: least odd prime 47 is impossible at dyadic order at least 47

There is no solution with exactly three distinct odd prime factors,
smallest odd prime 47, and exponent of 2 at least 47. The checked
[symbolic reduction](rank-three-dyadic-prime-frontier-245212.tar.gz) gives
188 upper and 188 lower prefixes. The [ordinary replay](least47-frontier-245212.log)
covered all but the final lower prefix. The [last prefix](least47-last-low-245212.log)
checked every fixed length product 2,163–2,322, then primes 4,875,265 through
140,686,190. That combined interval contained 7,608,357 primes and 685
last-divisor candidates; every row reported zero equalities.

The ordinary run took 54 seconds and the last prefix 26 minutes 24 seconds,
each with four workers. The [wide corner bound](rank-three-last-prime-corner-245212.md)
shortens the upper intervals; the fixed window and final lower interval use
exact GMP arithmetic following the Lean reduction.

Build `seven_far_245212.cpp` as in the
[least-17 replay](rank-three-least-seventeen-from-order-seventeen-245212.md):

```sh
python3 dyadic_prime_frontier_replay_245212.py ./rank-three-replay 47 \
  --workers 4 --last-count-floor 2323
```
