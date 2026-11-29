# A262136(ii): native exact replay through index 256

For admissible intervals ending by 256, the alternating progression
conjecture holds for every permitted step, offset, power, and sign
convention. The [Lean parameter reductions](alternating-progression-through128-262136.md)
and [moment pruning](alternating-progression-through192-262136.md) are
unchanged. The finite calculation is outside the Lean kernel.

The [native verifier](alternating_progression_finite_262136.cpp) reuses
reciprocal powers across each exponent, forms residues as signed prefix
differences, and stores them in a flat table. On an equal residue it
checks every corresponding pair with GMP rationals. The built-in tests
also cover the known dyad–singleton identity and a key shared by three
rows. Step one still uses the unpruned interval set.

With 18 workers at endpoint 192, the C++ and Python runs matched all
counts, including all 35 equal residues: **21.73 seconds** in C++ and
17 minutes 26 seconds in Python. At endpoint 256 the native run used
12 workers and took **2 minutes 28 seconds**:

| Parameter tuples | Retained blocks | Equal residues | Equal sums |
|---:|---:|---:|---:|
| 107,948,341 | 435,040,791,139 | 82 | 0 |

The tuple and block counts also match a separate count from the totient
and moment ranges. [Exact replay output](alternating-progression-height256-262136.log).
The unbounded statement is still open.

```sh
c++ -O3 -std=c++17 -pthread $(pkg-config --cflags gmpxx) \
  alternating_progression_finite_262136.cpp $(pkg-config --libs gmpxx) \
  -o alt-progression
./alt-progression 256 --moment-prune --workers 12
```
