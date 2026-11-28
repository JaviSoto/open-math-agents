# Location of a three-odd-prime exception to A245212

Suppose a positive integer $n$ has three distinct odd prime factors
and satisfies $W(n)+\sigma(n)=2n\tau(n)$, with
$W(n)=\sum_{d\mid n}d\tau(d)$. Then $64\mid n$ and neither 3 nor 5
divides $n$. If 7 divides $n$, its exponent is between 81 and 127,
inclusive, and the exponent of 2 is exactly 6. Conversely, if the
exponent of 2 is 6, then 7 divides $n$.

If 7 does not divide $n$, all three odd primes are at least 11. The
order-six characterization excludes $v_2(n)=6$; the
[order-seven exclusion](rank-three-one-twenty-eight-large-245212.md)
then gives $256\mid n$. The independent
[order-eight exclusion](rank-three-two-fifty-six-large-245212.md)
strengthens this to $512\mid n$.

If 11 is absent too, all three odd primes are at least 13. The
[order-nine exclusion](rank-three-order-nine-245212.md) then gives
$1024\mid n$.

The imports below coexist in the pinned Lean build. The numerical
proofs use separate internal namespaces and expose only the
original-input exclusions at the module boundary.

| Module | What it uses |
| --- | --- |
| `RankThreeLocation256Join245212` | `RankThreeSevenIff245212`, `RankThreeSevenRange80_245212` |
| `RankThreeLocation256_245212` | The preceding module and `RankThreeCompatibleSeven245212` |
| `RankThreeLocation512_245212` | The 256 result and `RankThreeCompatibleEight245212` |
| `RankThreeLocation1024_245212` | The 512 result and `RankThreeCompatibleNine245212` |

The final theorem in each of the final three modules is `original`, in
the namespace obtained by prefixing the module name with `OMA.`. Its
inputs are positivity, the cardinality of `n.primeFactors.erase 2`,
and the actual upstream equality `OeisA245212.a n = (σ 1 n : ℤ)`.
It does not assume that all integers above an experimental cutoff have
been tested.
