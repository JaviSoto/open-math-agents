# A245212: least odd prime 61 is impossible at dyadic order at least 61

There is no solution with exactly three distinct odd prime factors, least
odd prime 61, and exponent of 2 at least 61. The [Lean prefix
reduction](rank-three-dyadic-prime-frontier-245212.tar.gz) and [adaptive
corner bound](rank-three-adaptive-corner-245212.md) are unchanged.

The [ordinary replay](least61-frontier-245212.log) excluded 263 upper and
262 lower prefixes at orders 61 through 121 in 2 minutes 11 seconds.
The last lower prefix, at order 61 and exponent 61, took 15 minutes 48
seconds. Its [complete receipts](least61-last-low-245212.log) include
11,339 fixed products from 3,661 through 14,999 and 116 exact ranges
covering every middle prime from 13,838,401 through 36,609,523 at floor
15,000. The equality count is zero in every receipt. The finite check
uses exact arithmetic outside the Lean kernel.

Build `seven_far_245212.cpp` as in the [least-17 replay](rank-three-least-seventeen-from-order-seventeen-245212.md).
Run the replay and its independent coverage checker:

```sh
python3 dyadic_prime_frontier_replay_245212.py ./rank-three-replay 61 \
  --workers 8 --skip-last-low
python3 dyadic_near_checkpoint_245212.py ./rank-three-replay receipts.sqlite \
  61 61 61 --count-floor 15000 --workers 8 --max-chunk 500000
python3 dyadic_frontier_receipts_245212.py 61 15000 \
  --ordinary least61-frontier-245212.log --last-low least61-last-low-245212.log
```
