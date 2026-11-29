# A245212: least odd prime 19 is impossible from order nineteen onward

No solution of the original A245212 divisor equation has exactly three
distinct odd primes, least odd prime 19, and dyadic exponent at least
19. The proof combines Lean reductions and an exact integer replay.

`OMA.DyadicNineteenAfter19Replay245212.original` is the original-input
adapter. It bounds the dyadic order by 37 and reduces to the following
60 prefixes. The [75-source Lean bundle](rank-three-least-nineteen-from-order-nineteen-245212.tar.gz)
checks the reduction; the explicit `Rows` premise is tested below.

| Order | 19 | 20 | 21 | 22 | 23–24 | 25–27 | 28–37 |
|---|---:|---:|---:|---:|---:|---:|---:|
| Largest exponent of 19 | 19 | 9 | 6 | 4 | 3 | 2 | 1 |

Run at the same [Lean and GMP pins as the least-17 proof](rank-three-least-seventeen-from-order-seventeen-245212.md):

```sh
python3 dyadic_prime_frontier_replay_245212.py ./rank-three-replay 19 \
  --workers 4 --last-count-floor 420
```

The [last low row](least19-last-low-245212.log) at order 19 and
exponent 19 explicitly checks each length product from 345 through
419. The remaining combined interval has 98,174 possible middle
primes from 130,449 through 1,446,347. The verifier covered all of them
with 1,777,390,614 exponent tests and 43,846,114 last-base tests,
finding zero equalities. This took 148.27 seconds on four workers; an
older search at the same floor was stopped after over 19 minutes.

All upper-side rows and the other 59 lower-side rows independently
finished with zero equalities. At the hardest upper row, the earlier
search made 1,647,749,544 last-exponent tests. The new version processed
the same 182,665 first exponents but did not need any of those terminal
tests, and the entire upper row took 4.33 seconds. The
[discrete-defect bound](RankThreeDiscreteDefect245212.lean) explains why
the terminal window is empty there; ambiguous cases in other rows are
kept and checked exactly.
