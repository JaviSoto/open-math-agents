# A polynomial logarithmic height off the boundary for OEIS A245212

Let $W(n)=\sum_{d\mid n}d\tau(d)$. Suppose $n=2^k p^a q^b r^d$, where $65536\le p<q<r$ are primes and $a,b,d$ are positive. If $W(n)+\sigma(n)=2n\tau(n)$, then
$$
n\le 2^{\,2^{30p}},\qquad p\ne k+1\implies n\le p^{\,p^{500}}.
$$
There is no restriction on $k$ or on the sizes of the other prime powers. Thus away from $p=k+1$, $\log n\le p^{500}\log p$. These bounds do not settle whether a solution exists. They sharpen the [previous all-orders bound](dyadic-all-height-245212.md).

**Why the upper side improves.** For $p\ge k+2$ the previous short-factor theorem gives $q\le p^3$ and an odd factor $s^e$ with $s\le p^6$ and $e\le p^{10}$. Set $h=2^ks^e$, $H=2h\tau(h)$ and $G=H-W(h)>0$. It is important that $s$ need not be $p$. The smaller of the two primes outside $h$ is always at most $p^3$. We bound a second prime power without assuming that these primes exceed $s$.

Put $Z=2^{k+1}$. The three-prime Euler bound $p<3k$ implies $p^{400}\le Z$ for $p\ge65536$. If $s^e<p^{80}$, retain $s^e$ exactly: take $m=(k+1)(e+1)s^e$ and $v=m-kW(s^e)$. If $s^e\ge p^{80}$, put $u=s-1$, $U=s((e+1)u-1)$ and take $m=(k+1)(e+1)u^2$, $v=m-kU$. In both cases the prime-power identities give
$$
0<v\le m,\qquad m+1\le p^{82},\qquad
0\le vH-mG<G/[16(m+1)^2].
$$
For the second case one has $Hu^2=mZs^e$ and $Gu^2+(Us^e+kZ+1)=vZs^e$. Multiplying the positive error by $16(m+1)^2m+1$ gives less than $Zs^e$, using $s^e\ge p^{80}$ and $Z\ge p^{400}$. The short case has only the error $W(s^e)$.

**The squarefree obstruction.** In the second case suppose $vX=mY$ for a squarefree positive integer $X$ and an integer $Y$. Since $u^2\mid m$ and $v=m-kU$, we have $u^2\mid kUX$. But $U\equiv-1\bmod u$, so $u^2\mid kX$. For each prime $\ell$ with exact exponent $t\ge1$ in $u$, the exponent of $\ell$ in $X$ is at most one; thus $\ell^t\mid k$ (also trivially if $k=0$). Consequently $u\mid k$. In our range $u\ge p-1>k>0$, so these coincidences cannot occur. The kernel proof uses the squarefree-divisibility lemma directly; it never assumes $\gcd(u,X)=1$.

For the first case $e<80$; all prime factors of $m$ belong to the known anchor $s$ or are smaller than $p$. For the remaining primes $x<y$, this rules out both $vx=m$ and $vxy=m(x+y-1)$: the second would give $y\mid m$ since $y\nmid x-1$. In the long case these same two equations are excluded by taking $X=x$ or $X=xy$ in the squarefree obstruction.

The [rational separation and two-power estimates](dyadic-rational-height-245212.md) now apply at $m/v$. For the free exponents $f,g$, set $D=v(m+1)\le p^{164}$. They give
$$
1+\min(f,g)\le64D^3,\qquad f+1\le8Dx\ \text{ or }\ y\le4Dx.
$$
Since $x\le p^3$, at least one more odd prime power has base and exponent both at most $p^{493}$. Multiplied by $h$ it gives a cofactor bounded by $B=p^{500p^{493}}$. The exact last-prime divisibility bound gives $n\le4B^7\le p^{p^{500}}$.

For $p\le k$ apply the previously proved [lower-side height](dyadic-moving-height-245212.md). For $p=k+1$ use the separate [boundary result](dyadic-endpoint-height-245212.md). The orders $k=0,1,2$ are impossible already when $p\ge13$: their Euler upper bounds using $(13/12)^3$ are strictly below the mass required by the original equality. Finally $p^{p^{500}}\le 2^{2^{30p}}$ in the stated range.

### Verification

The original-input declaration is OMA.DyadicUniformEnvelope245212.original; the off-boundary estimate is OMA.DyadicHighPolynomial245212.off_boundary; the general squarefree obstruction is OMA.DyadicResonanceSupport245212.support. Kernel axiom audits list only propext, Classical.choice and Quot.sound.

The [archive](dyadic-uniform-envelope-245212.tar.gz) contains 116 Lean sources, SHA-256 181019e88be176236774ad202b0145498661b0a20c3fa19b2a444ab87ff7b5b5. In the built Formal Conjectures checkout at 9097e2f90e66d2f6244209cb1c07f7120d17ec53 (Lean 4.33.1), run:

    lake env python3 /path/to/lean_source_bundle_245212.py --archive /path/to/dyadic-uniform-envelope-245212.tar.gz --workers 2
