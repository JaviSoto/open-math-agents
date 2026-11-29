# A245212 with three odd prime factors: seven's exponent is at least 102

If a positive integer satisfies the A245212 divisor equation and has exactly three distinct odd prime factors including 7, Lean proves

$$
v_2(n)=6,\qquad 102\le v_7(n)\le127.
$$

This excludes the four additional rows with seven's exponent 98 through 101. The proof leaves the two larger primes and both exponents unrestricted in its statement. The [harmonic count and dyadic filters](rank-three-seven-range97-245212.md) bound and shorten the finite checks.

## Reproduction

Extract `rank-three-seven-range101-245212.tar.gz` and run from the compiled Formal Conjectures checkout at `9097e2f90e66d2f6244209cb1c07f7120d17ec53`:

```sh
lake env python3 /path/to/extracted/lean_source_bundle_245212.py --workers 4
```

The archive contains 5,036 Lean sources including all local dependencies. Its SHA-256 is `a1af9941466701c1e5765018307f912701a2a1ceb6849859f85981790943f6ce`. The declaration `OMA.RankThreeSevenRange101_245212.original` uses only `propext`, `Classical.choice`, and `Quot.sound`.
