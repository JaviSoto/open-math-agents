# Dyadic order nine away from the least odd prime eleven

If $n>0$ has exactly three odd prime divisors, all at least 13, and
$v_2(n)=9$, it does not satisfy $W(n)+\sigma(n)=2n\tau(n)$. Here
$W(n)=\sum_{d\mid n}d\tau(d)$, and all three odd exponents are unrestricted.

Write $n=512p^a q^b r^c$, with $13\le p<q<r$. The Euler inequality
requires $10240(p-1)(q-1)(r-1)\le9217pqr$. This gives $p\le28$ and
$q\le79$. For 1,295 possible bounded supports, a shortest exponent is
covered using the [support-dependent bound](rank-three-point-height-245212.md).
For example, the sufficient bound is 41 at $(17,23,5693)$. Each
integer in each proposed prime window is tested or discarded by a
primality check proved correct in Lean.

Seven initial pairs allow arbitrarily large $r$ under the Euler
inequality. At the following thresholds, the normalized contribution
of the first two odd prime powers already forces a strict contradiction
if both exponents are at least $j$:

| $p$ | $q$ | $j$ |
|---:|---:|---:|
|13|17|4|
|13|19|4|
|13|23|6|
|13|29|12|
|13|31|15|
|13|37|50|
|17|19|12|

For each pair it therefore suffices to check $1,\ldots,j-1$ for
either initial exponent. The other initial exponent and the last
prime power remain unrestricted in the proposition the verifier proves.

To reproduce the source and check it with the project's Lean 4.33.1 pin:

~~~sh
python3 rank_three_power_source_245212.py --k 9 --fast RankThreeFiveTwelveResearch245212.lean
python3 rank_three_eight_join_245212.py RankThreeFiveTwelveResearch245212.lean --k 9 --isolated --jobs 5 --cap 3500
~~~

All 120 ordinary Lean modules passed. The 428,119-byte single-source
version imports only the original upstream OEIS module and has SHA-256
`edd7eb5c322b845d77a050a35599d825acefbe43cb0ebcfcc39c42f6c3fd07d1`.
The modular proof exports `OMA.RankThreeCompatibleNine245212.original`.
Joining with the [previous dyadic orders](rank-three-location-245212.md)
proves that a three-odd-prime exception not divisible by either 7 or 11
is divisible by 1,024. The pinned audit of the combined original-input
theorem, `OMA.RankThreeLocation1024_245212.original`, reports only
`propext`, `Classical.choice` and `Quot.sound`.
