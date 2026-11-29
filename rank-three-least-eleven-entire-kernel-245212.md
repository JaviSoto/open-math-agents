# Excluding least odd prime 11 at every dyadic order at least 11

Let $n>0$ have exactly three distinct odd prime factors, the least being 11.
If $2^{11}$ divides $n$, then $n$ does not satisfy the equation defining
[OEIS A245212](https://oeis.org/A245212):
$W(n)+\sigma(n)=2n\tau(n)$, where $W(n)=\sum_{s\mid n}s\tau(s)$.
There is no upper bound on $n$ or its exponents in the statement.

The [previous calculation](rank-three-least-eleven-high-245212.md) reached
the same conclusion with Lean and an exact GMP search. The new proof checks
the entire implication in the Lean kernel, including every finite case.

## How the last prime intervals are checked

Write $n=2^k11^a q^b r^d$ with $11<q<r$ prime and all exponents positive.
The normalized weighted moment leaves 29 prefixes $2^k11^a$. For 28 of
them the prime-window and exponent certificates exclude the equality.
The remaining one is $h=2^{11}11^{11}$.

At this prefix we know $10582\le q\le414639$. For $q<50000$, the
[simultaneous rounding inequality](rank-three-least-eleven-short-245212.md)
forces $b\le21$ or $d\le8$, and in particular $b\le122$, $d\le44$.
For $q\ge50000$ the divisor-count bound gives $(b+1)(d+1)\le1053$.
These leave finite exponent pairs. Small moduli exclude many pairs without
choosing either prime. The others are handled by 1,050 intervals in $q$.
The intervals include composite integers; there is no prime-list oracle.

For a fixed pair $b,d$, define the polynomials
$w_b(t)=\sum_{i=0}^b(i+1)t^i$ and $s_b(t)=\sum_{i=0}^b t^i$,
and set $A=W(h),S=\sigma(h),H=2h\tau(h)$. A solution needs
$D(q)=H(b+1)(d+1)q^b-A(d+1)w_b(q)-S s_b(q)>0$ and
$(r-1)D(q)<Ad\,w_b(q)+S s_b(q)$.
Both $w_b(t)/t^b$ and $s_b(t)/t^b$ decrease weakly with $t>0$.
Thus $D(u)\le0$ rules out every $q$ in $[l,u]$. Otherwise an integer
$R$ satisfying

$$A[d+R(d+1)]w_b(l)+S(R+1)s_b(l)\le RH(b+1)(d+1)l^b$$

forces $r\le R$ throughout that interval. This exact inequality is
what the kernel checks at the lower endpoint.

Of the 1,050 intervals, 442 have nonpositive denominator, 64 contradict
$q<r$, 262 contradict the divisibility bound for $q^b$, 188 contradict its
counterpart for $r^d$, and 94 contradict simultaneous rounding. Fifty-five
groups of exponent rows cover every case. The Lean proof verifies coverage
as well as each arithmetic inequality.

## Reproduce the theorem

The archive `rank-three-least-eleven-entire-kernel-245212.tar.gz` contains
all 794 Lean source modules and the replay helper. Its SHA-256 is
`043a43fc75c0c1b77bc8a8bf716397584be60cc7ed350a7d45028a0afcc3f007`.
Extract it, then from a built Formal Conjectures checkout at
`9097e2f90e66d2f6244209cb1c07f7120d17ec53` run:

```sh
lake env python3 /path/to/RankThreeLeastElevenAll245212/lean_source_bundle_245212.py --workers 2
```

`OMA.RankThreeLeastElevenAll245212.original` takes the original integer and
its factorization hypotheses; `.sorted` takes the three ordered odd primes
and their exponents. Both use only `propext`, `Classical.choice` and
`Quot.sound`. No GMP, numerical solver or data download is part of the proof.
