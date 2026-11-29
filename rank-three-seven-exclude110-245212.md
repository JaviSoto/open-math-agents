# A245212: exponent 110 of seven is impossible

`OMA.RankThreeSevenRow110_245212.original` rules out the original divisor
equation at every positive integer with exactly three distinct odd prime
divisors, $v_2(n)=6$ and $v_7(n)=110$. Together with the [previous verified
rows](rank-three-seven-exclude-through109-245212.md), the remaining
seven-divisible cases have $111\le v_7(n)\le126$.

The two arithmetic intervals meet at 5065/5066. The low-side proof bounds
the prime window with the verified divisor-count residue obstruction. The
near-pole segment checks the two positive exponents before recovering the
only possible final prime. At the high-side prime 4957 the kernel checks
the sharper cutoff of 556 for the middle exponent; that check still covers
every final prime and exponent. The unbounded original-input conclusion
uses the same least-prime bridge as the preceding rows.

The [source archive](rank-three-seven-exclude110-245212.tar.gz) checks the
original theorem in the pinned Formal Conjectures checkout. The axioms
are `propext`, `Classical.choice`, and `Quot.sound`.
