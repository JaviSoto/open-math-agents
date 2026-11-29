# A245212: least odd prime 37 is impossible at dyadic order at least 37

There is no solution with exactly three distinct odd prime factors,
smallest odd prime 37, and exponent of 2 at least 37. The same
[Lean reduction](rank-three-dyadic-prime-frontier-245212.tar.gz) as for
[29 and 31](rank-three-least-29-and-31-245212.md) gives 142 upper and 142
lower prefixes.

The [ordinary replay](least37-frontier-245212.log) checked all except the
last lower prefix. The [remaining lower prefix](least37-last-low-245212.log)
checked every fixed length product from 1,333 through 1,492, followed by
the combined remaining window from middle primes 1,871,425 through
34,708,581. It checked 1,989,919 primes and 131 last-divisor candidates in
that combined window. No row had an equality. The last prefix took 130
seconds with four workers. The table and GMP arithmetic are separate from
the Lean kernel.

For the first length product, a coarse prime cutoff is 4,990,440,410.
The exact modular tests exclude all orientations before enumeration for
that product. The verifier checks the unsigned sieve limit after this
test and still rejects any surviving orientation above that limit.

Compile `seven_far_245212.cpp` with GMP as in the
[least-17 replay](rank-three-least-seventeen-from-order-seventeen-245212.md),
then run:

```sh
python3 dyadic_prime_frontier_replay_245212.py ./rank-three-replay 37 \
  --workers 4 --last-count-floor 1493
```
