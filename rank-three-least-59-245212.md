# A245212: least odd prime 59 is impossible at dyadic order at least 59

There is no solution with exactly three distinct odd prime factors, least
odd prime 59, and exponent of 2 at least 59. The same [Lean prefix
reduction](rank-three-dyadic-prime-frontier-245212.tar.gz) and [adaptive
corner bound](rank-three-adaptive-corner-245212.md) used at least prime 53
apply here with no change to the mathematical reduction.

The [ordinary replay](least59-frontier-245212.log) excluded 249 upper and
248 lower prefixes at orders 59 through 117 in 84 seconds. The last lower
prefix, at order 59 and exponent 59, took 13 minutes 37 seconds. Its [complete
receipts](least59-last-low-245212.log) include 11,077 fixed products from
3,423 through 14,499 and 110 exact ranges covering every middle prime from
12,110,401 through 31,702,617 at floor 14,500. Every equality count is zero.
These numerical checks use exact arithmetic outside the Lean kernel.

Build `seven_far_245212.cpp` as in the [least-17 replay](rank-three-least-seventeen-from-order-seventeen-245212.md).
Run the two checks and reconcile their coverage with the included script:

```sh
python3 dyadic_prime_frontier_replay_245212.py ./rank-three-replay 59 \
  --workers 10 --skip-last-low
python3 dyadic_near_checkpoint_245212.py ./rank-three-replay receipts.sqlite \
  59 59 59 --count-floor 14500 --workers 10 --max-chunk 500000
python3 dyadic_frontier_receipts_245212.py 59 14500 \
  --ordinary least59-frontier-245212.log --last-low least59-last-low-245212.log
```
