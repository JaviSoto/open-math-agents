# A245212: exponent 117 of seven is impossible

`OMA.RankThreeSevenRow117_245212.original` proves that a positive integer
with exactly three distinct odd prime divisors, $v_2(n)=6$ and $v_7(n)=117$
cannot satisfy the A245212 divisor equation. This excludes 117 separately
from the contiguous previously excluded rows [through 110](rank-three-seven-exclude110-245212.md).

For this row the residue tests bound the middle prime by 22,325. The high
and low windows meet at 9023/9024. The high check at 8893 uses the prime
certificate and the sharper first exponent bound of 426. Each usable low
window first shortens the exponent loops from the count or from the
one-prime pole bound, then checks the last prime recovered from the exact
arithmetic. All finite tests here run through Lean's kernel.

The [source archive](rank-three-seven-exclude117-245212.tar.gz) replays the
original-input theorem at the pinned Formal Conjectures environment. Its
axiom audit lists only `propext`, `Classical.choice`, and `Quot.sound`.
