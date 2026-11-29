# Faster exact finite checks of A261878(ii)

The [original parameter bounds](positive-progression-bounds-261878.md)
give a finite test at any endpoint bound. Two optional filters reduce
that test without changing the result for any admissible input:

- **Length filter.** Above power one, in an equal pair the later
  interval has at least `u` more terms than the earlier interval.
  At earlier start `j`, a partner starting after `j` can have at most
  `N-j` terms. An interval can therefore be the earlier one only if
  its length is at most `N-j-u`, and the later one only if its length
  is at least `u+1`. The enumeration retains the union of the two
  ranges at each start and leaves the first-power check unchanged.
- **Power and step bounds.** The [Lean obstruction](positive-power-obstructions-261878.md)
  excludes `m*m >= 4*u*N`. At even `m` it also excludes `u*u >= 2*N`,
  `m*m >= 18*N`, and `m**3 >= 54*u*N`. Those additional bounds take
  the published Shorey–Tijdeman prime-factor theorem as their input
  for steps greater than one.

All three exact replays had zero equal rational fractional parts:

| Endpoint bound | Parameter triples | Retained blocks | Workers | Time |
|---:|---:|---:|---:|---:|
| 160 | 203,166 | 561,264,179 | 4 | 28.43 s |
| 256 | 831,176 | 5,466,895,860 | 4 | 284.61 s |
| 320 | 1,624,038 | 16,299,973,253 | 12 | 286.46 s |

An independent count from totients and the two length ranges gives
the same totals. At 256 the original bounds would retain 17,250,449,205
blocks. At endpoint 32 the
all-rational regression reproduced zero equalities with and without
length filtering. First powers still use their exact common
denominator; above power one every modular match is rechecked using
exact rationals. All 78 modular matches at endpoint 320 failed that
comparison. The finite computation is outside the Lean kernel.

```sh
python3 positive_progression_finite_261878.py 320 --workers 12 \
  --length-prune --power-caps
```

The [index-160](positive-progression-height160-261878.log),
[index-256](positive-progression-height256-261878.log) and
[index-320](positive-progression-height320-261878.log) outputs include
the exact counts. The older enumeration remains the default. The
unbounded conjecture for all powers is open.
