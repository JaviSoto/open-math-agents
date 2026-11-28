# Excluding exponent 86 at seven in A245212

For a solution with exactly three distinct odd prime factors in which 7
divides the input, the original equality now forces
\(\nu_2(n)=6\) and **\(87\le\nu_7(n)\le127\)**.

The [exponent-85 theorem](rank-three-seven-range85-245212.md) left 86
as the first possibility. The modular count table bounds the smaller
of the other two primes by 6,681. The ordinary interval proof excludes
all choices up to 1,836, including the region where the first exponent
bound changes form. The [direct last-prime checker](CountWindowDirect245212.lean)
handles the remaining interval in 122 independent certificates. For each
possible exponent pair it computes the last prime from the divisor identity,
so it makes no numerical assumption about the size of that prime.

The [source archive](rank-three-seven-range86-245212.tar.gz) contains
`OMA.RankThreeSevenRange86_245212.original` and 3,197 dependencies.
The original-input theorem passed the pinned Lean kernel with only the
three standard axioms. Archive SHA-256:
`d2e12a544868e0c2a253c5cb8b23855cd23ae8bf428880812259a73cf88196d3`.
Replay using `lake env python3 /path/to/lean_source_bundle_245212.py --archive /path/to/rank-three-seven-range86-245212.tar.gz --workers 4` in the pinned Formal Conjectures checkout.
