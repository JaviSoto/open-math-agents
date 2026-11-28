# Two possible middle primes at dyadic order nine

Let $n>0$ have exactly three distinct odd prime divisors and suppose its
divisor sum equals A245212 at $n$. If $2^9$ exactly divides $n$, then
$$
n=512\cdot11^a q^b r^c,\qquad q\in\{97,101\},\quad r>q\text{ prime},\quad a,b,c\ge1.
$$
The last prime and all three exponents are unrestricted. This does not
assert existence for either remaining pair.

The [least-prime result](rank-three-order-nine-245212.md) and the earlier
orders leave 11 as the least prime. The Euler inequality then gives a
finite list of middle primes. For each middle prime above the threshold
where the same inequality bounds the last prime, there are 1,601 bounded
supports in total. On each such support the shortest exponent admits a
computed upper bound, and the proof checks the resulting prime windows.
Below that threshold, a pair whose two exponents are sufficiently long
already overshoots the required normalized divisor sum. Fixing either
shorter exponent leaves one moving prime power and one moving exponent.
The certificate treats these by exact integer inequalities and prime
windows, leaving the two stated pairs untested.

To reproduce this stage, first build the isolated order-nine and shared
tensor modules as in the preceding note. Then, in the research workspace:

~~~sh
python3 rank_three_order_nine_eleven_245212.py --jobs 5
python3 rank_three_nine_prefix_source_245212.py RankThreeNineElevenChecked245212.lean
~~~

The first command checks 257 ordinary Lean modules; the second bundles
the numerical proofs for distribution. Link their result with
`RankThreeNineMiddleGlue245212.lean` and `RankThreeNineTwoPairs245212.lean`.
The original-input theorem is `OMA.RankThreeNineTwoPairs245212.original`;
its axiom audit lists only `propext`, `Classical.choice` and `Quot.sound`.

The [complete source archive](rank-three-nine-middle-245212.tar.gz) includes
the preceding stages and the original-input theorem (3,633 modules, SHA-256
`6cbd3cbc6a5f0db4702f3d4aab308aafbb932bf241dccc3be55d5309a10fda5a`).
From the pinned Formal Conjectures checkout, the [replay tool](lean_source_bundle_245212.py)
can check it with `lake env python3 /path/to/lean_source_bundle_245212.py --archive /path/to/rank-three-nine-middle-245212.tar.gz --scratch /path/to/task-cache --workers 4`.
