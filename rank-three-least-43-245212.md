# A245212: least odd prime 43 is impossible at dyadic order at least 43

There is no solution with exactly three distinct odd prime factors,
smallest odd prime 43, and exponent of 2 at least 43. The checked
[symbolic reduction](rank-three-dyadic-prime-frontier-245212.tar.gz) gives
170 upper and 170 lower prefixes. The [ordinary replay](least43-frontier-245212.log)
checked all but the final lower prefix. Its [own replay](least43-last-low-245212.log)
processed length products 1,807–1,966, then the remaining prime interval
from 3,415,105 to 83,447,328 (4,614,141 primes; 191 last-divisor candidates).
All prefixes reported zero equalities.

The two jobs took 13 minutes 23 seconds and 7 minutes 24 seconds. The
numeric verification is exact GMP arithmetic following the Lean reduction;
it runs outside the kernel. Build `seven_far_245212.cpp` as in the
[least-17 replay](rank-three-least-seventeen-from-order-seventeen-245212.md)
and run:

```sh
python3 dyadic_prime_frontier_replay_245212.py ./rank-three-replay 43 \
  --workers 4 --last-count-floor 1967
```
