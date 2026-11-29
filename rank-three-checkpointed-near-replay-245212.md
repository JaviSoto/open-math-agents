# Resuming an interrupted A245212 lower-window replay

`dyadic_near_checkpoint_245212.py` runs the existing exact GMP proof one
middle-prime interval at a time. Keep its SQLite file and rerun the same
command after an interruption. A receipt can be reused only for the same
verifier executable, command and exact arithmetic input. An interrupted
chunk will run again; completed chunks are retained.

Build `seven_far_245212.cpp` as in the
[least-17 replay](rank-three-least-seventeen-from-order-seventeen-245212.md),
then run:

```sh
python3 dyadic_near_checkpoint_245212.py ./rank-three-replay receipts.sqlite \
  25 23 2 --count-floor 9 --workers 3 --max-chunk 64
```

This example produces eight receipts: five for fixed length products
below the floor and three for the consecutive middle-prime ranges. A
single `--dyadic-near-range` native command checks only the inclusive
range requested; its receipt gives the full interval separately and
does not certify any fixed products below the floor. The Python driver
certifies full coverage only after checking both parts.

The example covers the same 26 primes, 1,437 first exponents, 11,356
last-exponent tests, 4,252 base tests and two last-divisor candidates as
the existing full command, with zero equalities. It reuses all eight
receipts on a repeat. Removing the middle one and rerunning reused the
other seven and verified the missing range again. The native verifier
also rejects missing, reordered and extra prime data.
