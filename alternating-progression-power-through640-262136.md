# A262136(ii): exact replay through index 640

The [Lean prime-moment reductions](alternating-progression-prime-moment-262136.md)
and [resumable verifier](alternating-progression-power-checkpoints-262136.md)
rule out collisions in Sun’s alternating progression conjecture with
all admissible endpoints through index 640, for all allowed steps,
offsets, exponents and sign conventions. The finite search and rational
comparisons are outside the Lean kernel. The unbounded conjecture is open.

| Parameter tuples | Retained blocks | Equal residues | Equal rational sums |
|---:|---:|---:|---:|
| 39,634,147 | 1,476,365,897,447 | 1,229 | 0 |

The [exact run](alternating-progression-power-height640-262136.log)
used 12 workers on the Mac Studio and took 8 minutes 44 seconds. Every
residue match was compared using GMP rationals. A separate totient and
shape count matches the first two columns. The audit-only replay
read all 639 per-exponent receipts from SQLite and reproduced every
reported count without redoing any calculation.

Build the native program as in the checkpoint guide. Then run:

```sh
digest=$(shasum -a 256 ./alt-power | awk '{print $1}')
python3 alternating_progression_power_262136.py 640 --binary ./alt-power \
  --sha256 "$digest" --workers 12 --db /path/to/index640.sqlite
python3 alternating_progression_counts_262136.py 640 --prime-moment
```
