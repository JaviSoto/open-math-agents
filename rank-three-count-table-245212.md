# A shorter search at each remaining power of seven

Suppose a positive integer with three distinct odd prime factors satisfies
the divisor-sum equality for A245212 and is divisible by 7. The known
[location theorem](rank-three-seven-85-245212.md) gives the representation
\(n=64\cdot7^a p^b q^c\), where \(85\le a\le127\), \(7<p<q\) are prime
and \(b,c>0\). We can bound the smaller moving prime without trying any
values of either prime. For example:

| Exponent of 7 | Necessary \((b+1)(c+1)\) | Previous upper bound on \(p\) | New upper bound |
|---:|---:|---:|---:|
| 85 | ≥69 | 12,681 | 3,275 |
| 95 | ≥12 | 353,894 | 6,831 |
| 109 | ≥69 | 7,096,320 | 10,349 |
| 113 | ≥69 | 3,151,872 | 14,205 |
| 125 | ≥69 | 13,702,348 | 593,510 |
| 127 | ≥764 | 900,071,424 | 450,625,536 |

The complete table lowers the old bound in 38 of the 43 cases. These are
necessary conditions; reaching a row's lower divisor count does not produce a solution.

## Why the small modular checks work

Write \(h=64\cdot7^a\), \(N=(b+1)(c+1)\), \(T=h\tau(h)\),
\(S=\sigma(h)\) and \(A=\sum_{d\mid h} d\,\tau(d)\).
The divisor equality implies an identity between three products of prime-power
moments (weighted divisor sum, divisor sum and value times divisor count).
Reduce it modulo a power of 2, 3, 5 or 7. Both moving primes must be units.
If no pair of invertible residues satisfies the identity, the exponent pair
is impossible for *any* choice of the primes. The certificate checks both
orientations of each excluded exponent pair. Given a proven lower bound
\(N\ge L>S/(2T-A)\), the harmonic inequality then gives
\(p\le\lfloor4TL/((2T-A)L-S)\rfloor\). This bound decreases with \(L\).

The [generator](prime_count_screen_245212.py) prints every row with
`python3 prime_count_screen_245212.py 85 127`. The [124-module source archive](rank-three-count-table-245212.tar.gz)
contains the theorem `OMA.CountResidueTable245212.original`, the full table,
and its dependencies. SHA-256: `c909db01953bee7ebfcbe40d9aaccdc1dedc42aceddf004857983a76bd29335a`.
From the project's pinned Formal Conjectures checkout, run
`lake env python3 /path/to/lean_source_bundle_245212.py --archive /path/to/rank-three-count-table-245212.tar.gz --workers 4`.

The [original-input theorem](RankThreeSevenCounts245212.lean) recovers the
three odd primes from an arbitrary positive solution divisible by seven.
It bounds the middle prime by its specific table entry and hence by
450,625,536 across all cases; if seven's exponent is odd, at least one of
the [other two exponents is 6 modulo 8](rank-three-seven-exponent-classes-245212.md).
Its [full dependency archive](rank-three-seven-counts-245212.tar.gz) has
2,966 modules and SHA-256 `0edf7b228d869ae6dfaef84ae9cc11ac755eb4ebe264ab8bc6b12b3aedd76b00`.

At \(a=85\) the [shorter direct prime scan](rank-three-seven-prefix85-245212.tar.gz)
also excludes every prime through 2,275. Thus the middle prime is in
**[2,276, 3,275]** at this exponent, with \(b,c\) and the largest prime
still unrestricted. The 114-module archive contains the checked theorem
`OMA.CountWindowA85Through2275.original` (SHA-256
`a407fd24acb4a3409b2f8b869d0c2e078c524d8dcdf1daa9fd59473a83acafbc`).
After generating the full windows with `--window-dir`, use
`--window-dir DIR --prefix-through 2275` to link only the finished prefix.
