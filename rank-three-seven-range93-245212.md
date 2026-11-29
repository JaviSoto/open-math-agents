# A245212 with three odd prime factors: seven's exponent is at least 94

Let $n>0$ satisfy the A245212 divisor equation and have exactly three distinct odd prime factors, one of them 7. Lean now proves

$$
v_2(n)=6,qquad 94\le v_7(n)\le127.
$$

This extends the [earlier range through exponent 86](rank-three-seven-range86-245212.md) by excluding every exponent from 87 through 93. In each fixed row the two larger primes are allowed to vary, and their exponents have no unconditional search cutoff. Analytical bounds and exact arithmetic determine the finite checks.

The slowest case was $v_7(n)=89$ with middle prime $1811$. A first bound let its exponent be as large as 414,719. Instead, use the exact weighted and ordinary divisor sums of $64\cdot7^{89}$ modulo $7^{89}$. After scaling by 36, their residues are 769 and −762, while twice the divisor-count mass is zero. The resulting affine denominator has a strictly negative residue of absolute value less than half the modulus. It cannot vanish. Splitting on the last prime and retaining this denominator then reduces the first exponent to at most **3,447**. The kernel checked those rows in 72 independent blocks. The same modular argument gives a lower bound of $7^a/72$ whenever the affine denominator at exponent $a$ is positive.

## Reproduction

Extract `rank-three-seven-range93-245212.tar.gz`. From the compiled Formal Conjectures checkout at `9097e2f90e66d2f6244209cb1c07f7120d17ec53`, run:

```sh
lake env python3 /path/to/extracted/lean_source_bundle_245212.py --workers 4
```

The archive contains 4,058 Lean sources, including all local dependencies, and has SHA-256 `1398450dcdc8d58eefc854cb844f2b6ca6fbaf8cdcbf69e8636e53cca40ba5f4`. The declarations `OMA.RankThreeSevenRange89_245212.original` and `OMA.RankThreeSevenRange93_245212.original` were checked with only `propext`, `Classical.choice`, and `Quot.sound`.

The window generator `prime_count_screen_245212.py` can use `--middle-pole PRIME MODULE` to insert a separate certified proof for one difficult middle prime. For exponent 89 that argument is `--middle-pole 1811 RankThreeSevenPole1811_245212`. Its `pole_lines` helper generates the independent exponent blocks from an existing directory and certified upper bound.
