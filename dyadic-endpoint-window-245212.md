# The middle prime at the boundary of A245212

Suppose $n=2^{p-1}p^a q^b r^d$, with odd primes $p<q<r$ and positive exponents, satisfies $W(n)+\sigma(n)=2n\tau(n)$, where $W(n)=\sum_{s\mid n}s\tau(s)$. For $p\ge17$, put $U=(p-1)(a+1)$. Then
$$
U/2\le q\le16U^3.
$$
The common range $a+1\le2^{p-1}$ gives the stronger **$U/2\le q\le16U$**. Both bounds apply to all values of the other two exponents and of the largest prime. At the opposite endpoint $a+1=2^p$ the remaining factors must satisfy
$$
(b+1)(d+1)>(p-1)(2^p-1),\qquad
2q\ge(2^p)^2(p-1)^2.
$$
These are necessary conditions. In particular the loss of precision in the linear window near the endpoint reflects growth required by the original equation.

## An arbitrary coprime cofactor

Let $hm$ solve the equation with $\gcd(h,m)=1$. Write $m=q^jz$, $q$ its least prime, $j>0$, $\gcd(q,z)=1$ and $z>0$. Put $C=\tau(m)$, $N=2h\tau(h)C$, $E=N-W(h)C-\sigma(h)$ and $\omega=\#\{s\text{ prime}:s\mid m\}$. Then
$$
0<E,\qquad jN<((j+1)q+j)E,\qquad qE\le\omega N.
$$
The last bound is the earlier totient/reciprocal estimate; the strict lower cutoff here uses the terms $q^j$ and $q^{j-1}$ in the divisor sums. Specifically for $L=(j+1)q$ these give $LW(q^j)\ge(L+j)(j+1)q^j$, $L\sigma(q^j)>(L+j)q^j$. Multiply by the bounds $W(z)\ge z\tau(z)$ and $\sigma(z)\ge z$. Substitution into the original equality and cancellation of $m$ gives the stated lower cutoff for $q$. It holds for **any** prime divisor of $m$ with its exact multiplicity; choosing the least one gives both sides together.

## The integer that controls the boundary

Now $h=2^{p-1}p^a$. Set $u=p-1$, $T=a+1$, $Z=2^p$, $B=u(Z-1)$, $v=u(Z-T)+1$, $M=ZTu^2$, and $w=vC-B$. The earlier exact deficit identity gives $T\le Z$. On substituting the first two prime powers into $E$ one has the following integer equality:
$$
u^2E+(uZ+1)C-B=p^{a+1}w.
$$
Its left side is positive, so $vC>B$. Combining it with $u^2N=p^{a+1}MC$ gives
$$
jMC<((j+1)q+j)w.
$$
In particular $M<(2q+1)v$. Because $v\le uZ$, this implies $uT\le2q$. At $T=Z$, $v=1$, giving both endpoint inequalities. No assumption on the number of prime factors of $m$ is used for these lower bounds.

For the other direction, the correction $(uZ+1)C-B$ is at most $p^{a+1}w/2$ in either of the following cases:

- $p\ge8$ and $a\ge p$: positivity of $w$ gives $C\le(B+1)w$, while $2(uZ+1)^2\le p^{a+1}$.
- $p^{a+1}\ge16$, $2T\le Z$ and $C\ge4$: since $4w\ge uZC$, the correction is at most $8w$.

Thus $qw\le2\omega MC$ in both cases. In the second case, $q\le8\omega uT$ follows by canceling $uZC$. In the remaining half $Z<2T$ one has $a\ge p$, and $B+1\le uZ<2uT$. Therefore $q\le2\omega M(B+1)\le8\omega(uT)^3$. With $m=q^b r^d$ we have $C\ge4$ and $\omega=2$, as required.

## Verification

The [Lean source archive](dyadic-endpoint-window-245212.tar.gz) contains 52 modules, SHA-256 7561d064dc00021d909866722d7abe9c566111c044101e5d18e0e9d1cc872a8a. The principal results are OMA.CofactorWindow245212.two_sided; OMA.DyadicEndpointWindow245212.original and .three; and OMA.DyadicEndpointCubic245212.general and .three. The pinned kernel's axiom audits list only propext, Classical.choice and Quot.sound.

From the built Formal Conjectures checkout at 9097e2f90e66d2f6244209cb1c07f7120d17ec53, using Lean 4.33.1:

    lake env python3 /path/to/lean_source_bundle_245212.py --archive /path/to/dyadic-endpoint-window-245212.tar.gz --workers 2
