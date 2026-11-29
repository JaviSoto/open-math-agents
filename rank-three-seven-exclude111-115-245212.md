# A245212: Lean excludes exponents 111 and 115 of seven

The Lean kernel now rules out $v_7(n)=111$ and $v_7(n)=115$ at dyadic order
six with exactly three distinct odd prime divisors. The final theorem takes
the original divisor equality, not a certificate assumption.

These are two more all-Lean cases of the [complete seven-divisibility
exclusion](seven-all-windows-245212.md). That wider result uses Lean bounds
and an independently replayed exact GMP search. Here Lean checks the entire
arithmetic for the two indicated exponents. The respective prime windows
meet at 5431/5432 and 7432/7433. For 111, the high-side proof at the prime
5309 checks primality separately from the arithmetic interval, so it avoids
the previous large primality reduction without changing the bounds.

The [source archive](rank-three-seven-exclude111-115-245212.tar.gz) includes
the exact 2,481 sources and replay instructions. Its SHA-256 is
`1f307b572007d75f6fa194a5652cbfac8e93cba846c705dc93302c49f802bbfb`.
The checked statement is `OMA.RankThreeSevenRows111115_245212.original`;
only `propext`, `Classical.choice`, and `Quot.sound` are used.
