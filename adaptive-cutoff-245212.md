# An absolute dyadic cutoff outside one boundary in A245212

Write $W(n)=\sum_{d\mid n}d\tau(d)$. The [A245212](https://oeis.org/A245212) equation is $W(n)+\sigma(n)=2n\tau(n)$. Let $n=2^kp^aq^br^d$ satisfy it, where $p<q<r$ are odd primes, $a,b,d>0$ and $k\ge0$. Then

$$p=k+1\quad\text{or}\quad k<524288\ \text{ and }\ p\le1572860.$$

Thus an order $k\ge2^{19}$ forces its successor to be the least odd prime. This excludes all such orders for which $k+1$ is composite or even. It gives necessary conditions; it does not exhibit a solution at the exceptional boundary or test all orders below the cutoff.

## Adaptive integer separation

For any fixed number $s$ of distinct odd primes, with positive exponent lengths $E_i=e_i+1$ and $k\ge8$, we obtain the stronger general estimate

$$2^{k+1}-1 < \left[8(s+1)2^s(k+1)\prod_i E_i\right]^{6^s}.$$

The [fixed-rank dyadic height proof](fixed-rank-dyadic-height-245212.md) supplies three local approximations: keep the entire prime power, keep just the prime base, or discard it. In all three modes the local denominator contains $E_i$; its additional factor is respectively $p_i^{e_i}$, $(p_i-1)^2$, or $1$. For a retained or discarded coordinate the error is at most two divided by the first omitted scale. The rounded score is never exactly $k+1$, so its distance from $k+1$ is at least the reciprocal of its denominator.

Start with budget $B=8(s+1)2^s(k+1)\prod E_i$. Whenever an unselected base $p_i$ is at most the current budget, multiply the budget by $p_i^2$. Whenever an unselected power $p_i^{e_i}$ is at most the current budget, multiply by that power. Each scale can enter once, and the process stops after at most $2s$ additions. All remaining scales exceed the resulting budget $N$. The final budget is at most $B^{6^s}$: a base step costs at most a cube, a power step at most a square. Known scales may be included at the start, at their actual cost.

Use the exact mode wherever the full power was selected, the base-only mode wherever just the base was selected, and otherwise discard it. The cleared denominator is at most $N/[8(s+1)2^s(k+1)]$. If $2^{k+1}-1\ge N$, the unrounded score differs from $k+1$ by at most $2^s(k+1)/N$ from the actual equation, and rounding adds at most $2s2^s(k+1)/N$. Their sum is strictly less than the reciprocal denominator, a contradiction.

## The numerical cutoff

In rank three start with $p$ and $q$ selected. This costs $p^2q^2$, and leaves one base and three power steps, of combined degree $3\cdot2^3=24$. In particular

$$2^k < [256(k+1)(a+1)(b+1)(d+1)p^2q^2]^{24}.$$

Suppose $k\ge524288$ and put $t=3k$. The existing prefix bounds give $k<2p$ and $p<t$, so $p>65536$. If $p\le k$, the [moving height](dyadic-moving-height-245212.md) gives each exponent at most $p^{128}$; the second prime is at most $p^{88}$. The bracket is at most $2048(k+1)p^{562}\le t^{564}$.

If $p\ge k+2$, the [off-boundary height](dyadic-uniform-envelope-245212.md) gives each exponent at most $p^{500}$. The second prime is at most $p^3$, and at least one of the three exponent lengths is at most $p^{10}$. Their product is at most $4p^{1010}$, putting the bracket below $1024(k+1)p^{1018}\le t^{1020}$. Both cases imply $2^k<(3k)^{24480}$. At $k=2^{19}$ this is impossible because $3k\le2^{21}$ and $21\cdot24480=514080<524288$. For larger $k$, increasing $k$ by one at most doubles the polynomial: $(k+1)^j\le2k^j$ when $2j\le k+1$. The dyadic power doubles each time. Finally $k<524288$ gives $p<3k\le1572861$ for $k\ge3$; when $k\le2$ the Euler cap already forces $p<13$.

## Verification

The [source archive](adaptive-cutoff-245212.tar.gz) contains 154 modules. SHA-256: `cd8b6743a684b73b1221926d70e914212f98b46530a1bd05ea9b2108198ae9e3`. The original-input theorem is `OMA.AdaptiveCutoff245212.original`; the arbitrary-rank estimate and its seeded form are `OMA.AdaptiveRankGap245212.unseeded` and `seeded_bound`. From the built Formal Conjectures checkout at `9097e2f90e66d2f6244209cb1c07f7120d17ec53` (Lean 4.33.1), run:

    lake env python3 /path/to/lean_source_bundle_245212.py --archive /path/to/adaptive-cutoff-245212.tar.gz --workers 2
