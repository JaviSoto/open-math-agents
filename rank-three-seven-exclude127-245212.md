# A245212: excluding the exponent 127 of seven

There is no solution to the A245212 divisor equation of the form

$$n=2^6\cdot7^{127}p^bq^c,\qquad 7<p<q\text{ prime},\quad b,c>0.$$

This excludes the entire row, with no bound on either prime or exponent in the theorem. Combining it with the [lower range](rank-three-seven-range101-245212.md), any positive solution with exactly three distinct odd prime factors including 7 has $v_2(n)=6$ and **$102\le v_7(n)\le126$**.

The [large-middle-prime exclusion](seven-exponent127-sharp-245212.md) leaves $294912\le p<2000000$. Write $m=7^{127}$. Integer separations at the one- and two-prime Euler limits are at least $m/6$ where used: the leading expressions have odd integer coefficients of $7m$, and a smaller remainder. For $q\le3\cdot10^{12}$ they bound $b,c$ by $10^{20}$. For larger $q$, a count and parity test gives $22\le b$, and the Euler separations give $b\le10^{10}$ and $c\le1400000$. The affine leading coefficient has positive gap at least $\lfloor m/72\rfloor$ when positive, which gives $q\le10^{37}$ in this second case.

Both regions now satisfy $1538p^2q^2(b+1)(c+1)<m$. Reducing the exact weighted-divisor defect modulo $m$ gives, without a sign assumption,

$$\min(p^{b+1},q^{c+1})\le S+A(b+c+2),$$

where $S$ and $A$ are the ordinary and weighted divisor sums for the fixed prefix. A bound on one prime power and the exact moment inequality for the other give $b,c\le46$. This is short enough to apply the stronger signed residue argument and replace the upper bound on the smaller prime power by $S$ alone. At that point one exponent is at most 19 and the other at most 41. A finite parity certificate shows those exponents cannot meet the necessary divisor count of at least 764.

## Reproduction

Extract `rank-three-seven-exclude127-245212.tar.gz`. From the compiled Formal Conjectures checkout at `9097e2f90e66d2f6244209cb1c07f7120d17ec53`, run:

```sh
lake env python3 /path/to/extracted/lean_source_bundle_245212.py --workers 4
```

The short archive has 95 Lean sources and SHA-256 `c0827c00e4810dd7ebd8653d23578ecabd58ee365feb6a6da0952c6a4e2627a6`. For the joined theorem use the same command with the script from `rank-three-seven-range102-126-245212.tar.gz` instead. It contains 5,045 sources and has SHA-256 `40ca8db7101cfa213289852b22f4ed04e9e45ff681b826aa77cbeed9fed4a904`. Both archives include all local dependencies. The declarations `OMA.SevenExponent127Closed245212.original` and `OMA.RankThreeSevenRangeClosed127_245212.original` checked with only `propext`, `Classical.choice`, and `Quot.sound`.
