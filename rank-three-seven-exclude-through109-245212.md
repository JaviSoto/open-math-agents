# A245212: excluding exponents 107 through 109 of seven

These three exact rows are now verified in Lean at the original integer with exactly three distinct odd primes and $v_2(n)=6$. Combined with the [previous exclusions](rank-three-seven-exclude-through106-245212.md), the only remaining seven-divisible cases have $110\le v_7(n)\le126$. No bound on the original integer is assumed.

For these rows the replay rebuilt 301 modules while reusing 1,097 matching objects. Narrow certificates handled the primes near the one-prime pole; each farther prime supplied its own smaller exponent bound before the arithmetic check recovered the possible final prime from the equation. The [source archive](rank-three-seven-exclude-through109-245212.tar.gz) checks `OMA.RankThreeSevenRowsThrough109_245212.original`, using the three standard Lean axioms only.
