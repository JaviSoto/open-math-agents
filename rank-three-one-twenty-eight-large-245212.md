# Dyadic order seven, least odd prime at least eleven

Let $n>0$ have exactly three distinct odd prime divisors, all at
least 11, and let the exact exponent of 2 in $n$ be 7. The proposed
equality in OEIS A245212 does not hold for such an integer.

Write $n=128p^a q^b r^c$ with $p<q<r$. The original equality
requires the Euler bound $2048(p-1)(q-1)(r-1)\le 1793pqr$.
This leaves 174 bounded supports and six pairs with unrestricted last
prime: (11,13), (11,17), (11,19), (11,23), (13,17), (13,19).
For the last pair, the product of the two exact factors at exponent 122
already exceeds its allowed value; one of the first two exponents is
therefore between 1 and 121. Two of those oriented cases have an
unusually small leading coefficient: $13^{73}$ with middle base 19,
and $19^{48}$ with middle base 13.

For either anchored factor, the moving-prime formula places the final
prime between integer roundings of a ratio. At fixed middle exponent
$b$, its numerator and denominator are bilinear in the final exponent
and $p^{-b}$. Rather than constructing $p^b$, use the rectangle
$[d_0,d_1]\times[0,p^{-\min(b,128)}]$. The four corners bound
each signed linear combination of numerator and denominator. On a
positive-denominator rectangle they enclose the possible final primes;
on a nonpositive one the original equality is impossible. The two
prime-power size inequalities shorten the exponent interval. For the
remaining primes $r$, test the necessary divisibility by
$r^{\min(d_0,3)}$ using modular exponentiation. Splitting unexcluded
intervals closes every case. All truncations and comparisons occur in
the proven integer verifier, including interval endpoints.

The two exceptional ranges contain 5,752 and 41,952 middle exponents.
Their joins and the original-equation exclusions `OMA.K7TensorMain.deep13`
and `.deep19` passed pinned Lean 4.33.1. The unrestricted final theorem
`OMA.SevenOriginal245212.original` includes these two rows and every
other finite or moving-prime case. Run
`python3 rank_three_seven_complete_245212.py --jobs 5` to rebuild it
from the modular proofs in the research workspace. Its kernel audit
reported only `propext`, `Classical.choice` and `Quot.sound`.

Reproduce the direct standalone in the research workspace with
`python3 rank_three_tensor_source_245212.py RankThreeOneTwentyEightResearch245212.lean`.
It imports only `FormalConjectures.OEIS.«245212»`; the final declaration
is `OMA.RankThreeOneTwentyEightLarge245212.original`. The 506,559-byte
source has SHA-256 `8a7a3ad472402e2a87d5665576001f318e961fe7e08900257c48385ce9151e41`.
The standalone itself also passed: 48 minutes 12 seconds elapsed,
2,754 MiB peak physical memory, and the same three standard axioms.
