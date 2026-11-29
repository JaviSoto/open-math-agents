# A245212: least odd primes 29 and 31 are impossible at or above their dyadic orders

There is no solution with exactly three distinct odd prime factors,
least odd prime 29 or 31, and exponent of 2 at least that least prime.
The [symbolic Lean reduction](rank-three-dyadic-prime-frontier-245212.tar.gz)
gives 103 and 113 finite prefixes respectively. The remaining arithmetic
premises are checked by the exact GMP replay below.

| Least odd prime | Upper and lower prefixes | Fixed length products in the last lower row | Middle primes in the combined last interval | Last lower time |
|---|---:|---|---:|---:|
| 29 | 103 each | 813–972 | 516,040 | 40.54 s (4 workers) |
| 31 | 113 each | 931–1090 | 745,326 | 175.53 s (3 workers) |

There were zero equalities in every row. The logs are
[29 upper and ordinary lower](least29-frontier-245212.log),
[29 final lower](least29-last-low-245212.log),
[31 upper and ordinary lower](least31-frontier-245212.log), and
[31 final lower](least31-last-low-245212.log).

## Why the final rows got shorter

If both complementary lengths are smaller than the middle prime and
that prime does not divide the fixed mass, the affine leading pole is
impossible modulo the middle prime. The discrete-defect bound then
allows the last-log comparison to shorten the **first** exponent, not
only the second one. `RankThreeDiscreteDefect245212.clipped_first`
proves this. When the strict side conditions fail, the original bound
and potential exceptional row are retained.

The native code also uses small residue masks before attempting a last
digit. For very large first powers, it checks that the leading portion
dominates both integer tails; `RankThreeDigitCompression245212.sign_from_single_power`
proves the sign rule. It verifies the last-divisor congruence using
modular powering and falls back to full integer division on ambiguous
digits. These changes reduced the already-verified least-17 final row
from 69.41 to 3.54 seconds in a separate checked replay. The initial
least-29 implementation at the same count floor was still running
when it was replaced after 22 minutes; the 40.54 seconds above is the
full successful replacement, including the fixed length products.

## Replay

Compile `seven_far_245212.cpp` with GMP as in the [least-17
replay](rank-three-least-seventeen-from-order-seventeen-245212.md), then
run the two complete families:

```sh
python3 dyadic_prime_frontier_replay_245212.py ./rank-three-replay 29 \
  --workers 4 --last-count-floor 973
python3 dyadic_prime_frontier_replay_245212.py ./rank-three-replay 31 \
  --workers 3 --last-count-floor 1091
```

The smaller intervals were originally checked before the final
optimizations, and the hardest two lower intervals were replayed with
the version published here. All numeric checks use exact arithmetic;
they are separate from the Lean kernel.
