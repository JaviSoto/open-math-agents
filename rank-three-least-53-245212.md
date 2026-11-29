# A245212: least odd prime 53 is impossible at dyadic order at least 53

There is no solution with exactly three distinct odd prime factors, smallest odd
prime 53, and exponent of 2 at least 53. The [Lean prefix reduction](rank-three-dyadic-prime-frontier-245212.tar.gz)
gives 219 upper and 219 lower prefixes: 53 at order 53 and 166 at orders
54 through 105. The two [order 53](least53-order53-frontier-245212.log) and
[orders 54–105](least53-order54-plus-245212.log) ordinary receipts cover
everything except the last lower prefix at order 53.

For that final prefix, the [exact fixed-count projection](fixed-count-projection-245212.md)
excluded all preceding length products 2,757 through 7,999. At floor 8,000
the remaining interval runs from middle prime 7,884,865 through 24,057,556.
The first 86 ranges were [checked at floor 3,072](least53-last-low-245212.log),
which includes every case at floor 8,000. The remaining [floor-8,000
receipts](least53-last-low-floor8000-245212.log) cover the interval through
24,057,556. Every exact arithmetic check returned zero equalities.

The [adaptive corner bound](rank-three-adaptive-corner-245212.md) let the
ordinary replay resume at order 54 and complete all its 166 upper and
166 lower prefixes in 31.37 seconds. The final lower replay took another
3 minutes 55 seconds after reusing the 86 wider receipts. The numerical
search uses exact arithmetic outside the Lean kernel.

Build `seven_far_245212.cpp` as in the [least-17 replay](rank-three-least-seventeen-from-order-seventeen-245212.md).
To replay from scratch:

```sh
python3 dyadic_prime_frontier_replay_245212.py ./rank-three-replay 53 \
  --workers 6 --skip-last-low
python3 dyadic_near_checkpoint_245212.py ./rank-three-replay receipts.sqlite \
  53 53 53 --count-floor 8000 --workers 6 --max-chunk 500000
```

On replay, reuse the same local database to retain completed ranges if
you interrupt the second command.
