# A245212 with three odd prime factors: seven's exponent is at least 98

If a positive integer satisfies the A245212 divisor equation and has exactly three distinct odd prime factors including 7, Lean proves

$$
v_2(n)=6,\qquad 98\le v_7(n)\le127.
$$

The proof adds the four rows with $v_7(n)=94,95,96,97$ to the [earlier range](rank-three-seven-range93-245212.md). Both larger primes and their exponents are unrestricted in the formal statement. Each row uses the existing certified interval below its affine singularity; above it, an exact harmonic count bounds $(b+1)(c+1)$ for the two remaining exponents. That bound cuts off both exponent loops. The exact dyadic residue further excludes exponent pairs before computing the final-prime window.

## Reproduction

Extract `rank-three-seven-range97-245212.tar.gz` and run the following from the compiled Formal Conjectures checkout at `9097e2f90e66d2f6244209cb1c07f7120d17ec53`:

```sh
lake env python3 /path/to/extracted/lean_source_bundle_245212.py --workers 4
```

The archive contains 4,538 Lean sources including all local dependencies. Its SHA-256 is `8b1afbf154d737f20ca7729855c9a3b690379831a3986c24128555977132d20d`. The declaration `OMA.RankThreeSevenRange97_245212.original` uses only `propext`, `Classical.choice`, and `Quot.sound`.
