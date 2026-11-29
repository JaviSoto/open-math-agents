# A262136(ii): exact replays through indices 640 and 704

The [Lean prime-moment reductions](alternating-progression-prime-moment-262136.md)
and [resumable verifier](alternating-progression-power-checkpoints-262136.md)
rule out collisions in Sun’s alternating progression conjecture with
all admissible endpoints through index 704, for all allowed steps,
offsets, exponents and sign conventions. The finite search and rational
comparisons are outside the Lean kernel. The unbounded conjecture is open.

| End index | Parameter tuples | Retained blocks | Equal residues | Equal rational sums |
|---:|---:|---:|---:|---:|
| 640 | 39,634,147 | 1,476,365,897,447 | 1,229 | 0 |
| 704 | 52,779,029 | 2,378,064,424,347 | 1,541 | 0 |

The [index-640 run](alternating-progression-power-height640-262136.log)
took 8 minutes 44 seconds on 12 workers. The [index-704 run](alternating-progression-power-height704-262136.log)
took 12 minutes 36 seconds on 14 workers. Every residue match was
compared using GMP rationals. A separate totient and shape count
matches both totals. The audit-only runs read all 639 and 703
per-exponent receipts from SQLite and reproduced every reported count
without redoing any calculation.

Build the native program as in the checkpoint guide. Then run:

```sh
digest=$(shasum -a 256 ./alt-power | awk '{print $1}')
python3 alternating_progression_power_262136.py 704 --binary ./alt-power \
  --sha256 "$digest" --workers 14 --db /path/to/index704.sqlite
python3 alternating_progression_counts_262136.py 704 --prime-moment
```
