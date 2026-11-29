# A polynomial logarithmic height on the moving diagonal of A245212

Let $p<q<r$ be odd primes and $n=2^p p^p q^b r^d$, with $b,d>0$.
Write $W(v)=\sum_{s\mid v}s\tau(s)$. If $n$ satisfies the
[A245212 equation](https://oeis.org/A245212), $W(n)+\sigma(n)=2n\tau(n)$, then

* $q<16p^6$ for every $p\ge13$.
* For $p\ge128$, $\min(b,d)+1\le64((p^2-1)^2+1)^3$ and
  **$n\le p^{5000p^{12}}$**.

Here $p$ is free. The result gives an explicit search height of polynomial
size in $p$ **on the logarithmic scale**. It does not exclude the diagonal.
The [earlier lower bound](dyadic-prime-staircase-245212.md) supplies
$2q\ge(p^2-1)^2$ independently.

### Where the two integers come from

Put $h=2^pp^p$, $H=2h\tau(h)$, $S=\sigma(h)$, $G=H-W(h)$,
$M=(p^2-1)^2$, $L=p(p-1)$, $u=p-1$, $Z=2^{p+1}$, $P=p^p$,
and $U=p(p^2-2)$. The integrated geometric sums give
$$Hu^2=MZP,\qquad Gu^2=ZP-[UP+pZ+1],\qquad Su^2=(Z-1)u(pP-1).$$
For $p\ge37$ the bracketed loss lies strictly between 0 and $p^3P$.
Expanding $Su^2-LGu^2$ gives
$u[p(U-1)P+(p^2-1)Z+p+1]>0$. Also $Su^2\le LZP$.
Consequently, whenever $(KM+1)p^3\le Z$ for a positive integer $K$,
$$M<H/G<M+1/K,\qquad L<S/G<L+1/K.$$
The inequality holds for $K=2$ from $p=37$ onwards and for
$K=16(M+1)^2$ from $p=128$ onwards. Both assertions use integer induction.

For $C=(b+1)(d+1)$, the harmonic bound gives $GC>S$ and
$q(GC-S)\le2HC$. Since $C\ge L+1$ and $S/G<L+1/2$, one gets
$GC\le(2L+2)(GC-S)$, hence $q<(4M+2)(L+1)$. At the six smaller
primes $13,17,19,23,29,31$, Lean evaluates the exact bound
$q\le\lfloor 2H C_0/(GC_0-S)\rfloor$ with $C_0=\max(4,\lfloor S/G\rfloor+1)$
and checks each is $<16p^6$.

### Why two free primes cannot cancel

For odd $q\le r$ and positive even $M$, let $z=q+r-1$ and
$D_0=qr-Mz$. This difference is odd. If $r\le4(M+1)^2$,
$z\le8(M+1)^2|D_0|$ follows from $|D_0|\ge1$.
When $q\ge2M+2$, $qr\ge(M+1)(q+r)$, giving the same bound.
Otherwise $q\ne M$, and for $r>4(M+1)^2$ the identity
$D_0=(q-M)r-M(q-1)$ gives $|D_0|\ge r/2$. Thus for all the bases,
$$z\le8(M+1)^2|qr-Mz|.$$
Perturbing $M$ to $H/G$ with the stronger accuracy above gives, for
$E=Hz-Gqr$,
$$Gz\le 16(M+1)^2|E|.$$
In particular $E\ne0$ even with no upper bound on $r$.

Let $N=1+\min(b,d)$, $A=W(h)$, $y=\sigma(q^b)/[(b+1)q^b]$ and
$w=\sigma(r^d)/[(d+1)r^d]$. Multiplicativity gives the exact identity
$$E=A(qw+ry-yw)-S(q-1)(r-1)yw.$$
Since $Ny,Nw\le2$ and $0\le y,w\le1$, this implies both
$EN\le2A(q+r)$ and $(-E)N^2\le4Sqr$.
Using $A,S\le H\le(M+1)G$ gives $N\le64(M+1)^3$. For the negative
sign one uses $Gqr=Hz+|E|$ to eliminate the unbounded product $qr$.

### Recovering the whole integer

The first-prime gap also gives $G\le2|qG-H|$: $q$ is prime and thus is
not the square $M$. Restore just its exponent in the same identity,
using $(b+1)y\le2$ and $w\le1$. One obtains
$b+1\le8(M+1)q$ or $r\le4(M+1)q$. Together with the shorter-length
bound, at least one of the factors $s^e\in\{q^b,r^d\}$ has
$s\le p^{11}$ and $e\le64p^{12}$. Its cofactor prefix
$t=2^pp^p s^e$ is at most $p^{706p^{12}}$.
For a remaining odd prime power $v$, the checked last-prime estimate
gives $v\le(W(t)+\sigma(t))^2\le4t^6$. Hence $n\le4t^7$,
which implies the stated bound.

### Replay

The archive `dyadic-diagonal-height-245212.tar.gz` contains all 39 Lean
sources and the replay script. SHA-256:
`f9a7d973019bc9280760dc7960b6b54154f3972fa8d910d4a75146aafb03a667`.
Extract it, then run the following from a built Formal Conjectures checkout at
`9097e2f90e66d2f6244209cb1c07f7120d17ec53` (Lean 4.33.1):

```sh
lake env python3 /path/to/DyadicDiagonalHeight245212/lean_source_bundle_245212.py --workers 2
```

The final theorem is `OMA.DyadicDiagonalHeight245212.original`. The
intermediate declarations are `OMA.DyadicDiagonalWindow245212.upper`,
`OMA.DyadicDiagonalEuler245212.gap`, and `OMA.DyadicDiagonalLength245212.original`.
All four were checked with only `propext`, `Classical.choice` and `Quot.sound`.
