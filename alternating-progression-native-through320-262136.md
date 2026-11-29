# A262136(ii): all progression parameters checked through index 320

Every admissible instance of Sun’s alternating progression conjecture
with endpoints at most 320 holds, for every allowed step, offset, power
and sign convention. This run uses the earlier [Lean reductions](alternating-progression-through128-262136.md)
and [basic moment filter](alternating-progression-through192-262136.md)
unchanged. It extends the [native exact check through 256](alternating-progression-native-through256-262136.md).

| Parameter tuples | Retained blocks | Equal residues | Equal rational sums |
|---:|---:|---:|---:|
| 263,956,747 | 1,656,272,557,173 | 194 | 0 |

An independent count from the totient and moment ranges gives the same
tuple and block totals. The run took 8 minutes 56 seconds with 12 workers
on the Mac Studio. [Exact output](alternating-progression-height320-262136.log).
Every modular collision was compared using GMP rationals; these finite
checks are outside the Lean kernel. The unbounded conjecture is open.

Build the [verifier](alternating_progression_finite_262136.cpp) as in the
index-256 report, then run:

```sh
./alt-progression 320 --moment-prune --workers 12
```
