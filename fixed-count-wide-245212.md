# A245212 fixed-count replay beyond 32-bit middle primes

At order 73, least prime 73, and exponent 73, the exact check at
length product 5,292 hit the native verifier's 32-bit middle-prime
cutoff. The remaining orientation had exponents 83 and 62, with a
refined middle-base interval from 4,123,296,577 through 6,342,538,725.
The analytic sieve had previously returned before scanning this
interval because its width exceeded two billion.

The [checkpoint driver](dyadic_near_checkpoint_245212.py) now uses
the [bounded-memory exact sieve](fixed_count_projective_245212.py)
without that width limit when the native cutoff would overflow.
The smaller case behavior stays unchanged. It scans fixed-size
bitsets, applies the same necessary residue conditions, and verifies
every surviving integer with exact terminal arithmetic. Exceeding the
candidate budget still returns an explicit unproved result, not an
exclusion.

On the failing orientation, 31 modulus masks reduced the interval
to six integer candidates in 1.16 seconds; all six failed the exact
terminal equality. The same fixed-count request now excludes all
34 orientations at product 5,292 without calling the native fallback.
This is a numerical exclusion for that product, independent of the
later prime-window replay.

```sh
python3 - <<'PY'
from fixed_count_projective_245212 import certify_projected
result = certify_projected(73, 73, 73, 5292, max_width=None)
assert result["status"] == "proved"
print([row["projection"] for row in result["rows"] if "projection" in row])
PY
```

## Parallel fixed-product checks

The checkpoint driver can also distribute the independent analytic
products with `--fixed-workers`. The parent still writes SQLite and
prints the same ordered receipts; any unproved analytic result still
uses the native verifier. The separate `--workers` option controls
the native middle-prime replay.

For least prime 61, products 3,661 through 6,000 produced the same
2,340 ordered receipts in both settings. The serial run took 5.72
seconds and the eight-process run took 0.86 seconds. A separate full
small replay produced the same seven receipts, including native
fallbacks and the prime interval, through both paths.
