# A245212: least odd prime 71 is impossible at dyadic order at least 71

There is no solution with exactly three distinct odd prime factors,
smallest odd prime 71, and exponent of 2 at least 71. The [Lean prefix
reduction](rank-three-dyadic-prime-frontier-245212.tar.gz) and [adaptive
corner bound](rank-three-adaptive-corner-245212.md) are unchanged.

The [ordinary replay](least71-frontier-245212.log) checked 314 upper and
313 lower prefixes at orders 71 through 141 in 2 minutes 32 seconds.
The final lower prefix, at order 71 and exponent 71, took 18 minutes 39
seconds. Its [exact receipts](least71-last-low-245212.log) include
35,029 fixed products from 4,971 through 39,999 and 136 ranges covering
middle primes 25,401,601 through 58,011,076 at floor 40,000. The
equality count is zero in each receipt. Both runs use the [previously
checked residue-mask verifier](rank-three-least-67-245212.md).
The numerical checks use exact arithmetic outside the Lean kernel.

Build [the verifier](seven_far_245212.cpp) as in the [least-17 replay](rank-three-least-seventeen-from-order-seventeen-245212.md),
then run:

```sh
python3 dyadic_prime_frontier_replay_245212.py ./rank-three-replay 71 \
  --workers 12 --skip-last-low
python3 dyadic_near_checkpoint_245212.py ./rank-three-replay receipts.sqlite \
  71 71 71 --count-floor 40000 --workers 14 --max-chunk 500000
python3 dyadic_frontier_receipts_245212.py 71 40000 \
  --ordinary least71-frontier-245212.log --last-low least71-last-low-245212.log
```
