# A262136(ii): all progression parameters checked through index 192

The [Lean parameter bounds](alternating-progression-through128-262136.md)
reduce the conjecture for any fixed maximum endpoint to a finite search.
This extends the exact check from 128 to 192 for all steps, offsets,
powers and both of Sun’s sign conventions at that height. The conjecture
with no endpoint bound remains open.

When $u>1$, mixed lengths of different parity cannot collide. Even
blocks can only match another half-length congruent modulo
$d=u/\gcd(u,m)$, and odd blocks can only match another midpoint modulo
the same $d$. Equal half-lengths and equal midpoints already have distinct
values. The `--moment-prune` option therefore omits a block if its
half-length or midpoint has no other possible representative. It keeps
the full search at step one, where the mixed-parity exclusion does not
apply.

At endpoint 64, the validated filter reduced the number of blocks from
348,009,100 to 109,423,473 and runtime from 6.38 to 2.92 seconds using 12
workers. At endpoint 192 it examined **34,067,047** parameter tuples and
**77,683,363,961** remaining blocks. All **35** equal residues were
compared using exact fractions; none had equal rational magnitude.
The run took 17 minutes 26 seconds with 18 workers on the Mac Studio.
The [full result](alternating-progression-height192-262136.log) is one
line with the exact totals.

```sh
python3 alternating_progression_finite_262136.py 192 \
  --moment-prune --workers 18
```

The unpruned verifier remains the default to reproduce the earlier
counts. The numerical search is separate from the Lean-checked bounds.
