# A245212: least odd prime 67 is impossible at dyadic order at least 67

There is no solution with exactly three distinct odd prime factors, least
odd prime 67, and exponent of 2 at least 67. The [Lean prefix
reduction](rank-three-dyadic-prime-frontier-245212.tar.gz) and [adaptive
corner bound](rank-three-adaptive-corner-245212.md) are unchanged.

The [ordinary replay](least67-frontier-245212.log) excluded 294 upper and
293 lower prefixes at orders 67 through 133. The last lower prefix at
order 67 and exponent 67 took 8 minutes 23 seconds on 16 workers. Its
[receipts](least67-last-low-245212.log) include 25,577 fixed products
from 4,423 through 29,999 and 125 exact ranges covering middle primes
20,142,145 through 47,248,754 at floor 30,000. The equality count is
zero in every receipt. These numerical checks use exact arithmetic
outside the Lean kernel.

## Faster terminal exponent checks

Divide the integer balance equation by the full common divisor of its
three coefficients. Reducing this equation modulo 3, 5 and 7 gives a
necessary condition on the last exponent once the middle prime and
exponent are known. For middle primes above 7, both odd prime bases
are units in these rings. The moment recurrences have periods 6, 20
and 42 respectively. The implementation checks that each recurrence
and its exponent-dependent coefficient return to the initial state.
It builds a mask permitting an exponent only if some possible last
residue survives, then intersects the three masks with the existing
dyadic filter. An exact equality survives all four tests.

At order 59 and floor 14,500, a [same-interval replay](rank-three-residue-mask-benchmark-245212.log)
covered the middle interval 20,000,000 through 20,099,999 with four
workers. It reduced terminal tests from 93,166,430 to 29,045,210 and
wall time from 9.22 to 3.69 seconds. Both runs found four divisor
candidates and zero equalities. The ordinary least-67 replay used the
previous verifier; the final prefix used the new one.

Build [`seven_far_245212.cpp`](seven_far_245212.cpp) as in the [least-17
replay](rank-three-least-seventeen-from-order-seventeen-245212.md).
The updated verifier can rerun both parts:

```sh
python3 dyadic_prime_frontier_replay_245212.py ./rank-three-replay 67 \
  --workers 16 --skip-last-low
python3 dyadic_near_checkpoint_245212.py ./rank-three-replay receipts.sqlite \
  67 67 67 --count-floor 30000 --workers 16 --max-chunk 500000
python3 dyadic_frontier_receipts_245212.py 67 30000 \
  --ordinary least67-frontier-245212.log --last-low least67-last-low-245212.log
```
