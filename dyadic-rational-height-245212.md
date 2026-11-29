# A uniform height for moving dyadic orders in A245212

Let $p<q<r$ be odd primes, and write $n=2^k p^a q^b r^d$ with positive exponents. If $p\ge128$, $p\le k$, $8\nmid k$, and $a\ge16$, then the [A245212](https://oeis.org/A245212) equality
$$
W(n)+\sigma(n)=2n\tau(n),\qquad W(n)=\sum_{s\mid n}s\tau(s)
$$
implies **$n\le p^{p^{102}}$**. Thus fixing the least odd prime makes this region an explicitly bounded search, with a bound polynomial in $p$ on the logarithmic scale. The theorem does not exclude every candidate in that search.

More generally replace $8\nmid k$ by $2^{v_2(k)}\mid (k+1)(a+1)(p-1)^2$. In particular the result applies to all odd $k$. The proof has no numerical tables.

### Separating the two free primes

Write $h=2^kp^a$, $H=2h\tau(h)$, $G=H-W(h)$, $u=p-1$, $Z=2^{k+1}$, $P=p^a$. The [prime staircase](dyadic-prime-staircase-245212.md) and [next-prime estimate](dyadic-next-prime-245212.md) give $k<2p$, $a\le p$, and $q\le p^{88}$. The harmonic inequality gives $G>0$. Set
$$
M=(k+1)(a+1)u^2,\quad U=p((a+1)u-1),\quad V=M-kU .
$$
The divisor sums give $Hu^2=MZP$ and $Gu^2=VZP-(UP+kZ+1)$. In particular $V>0$. From $32768p^{15}\le2^p$, $P\ge p^{16}$, and $M\le4p^4$ one obtains
$$
0\le VH-MG<G/[16(M+1)^2].
$$

The rational approximation $M/V$ separates simultaneously from the integer $q$ and from $qr/(q+r-1)$. Indeed write $k=fj$, $j$ odd and $f\mid M$, and note that $U$ is odd. If $Vx=My$ for odd integers $x,y$, then $(M/f)(x-y)=jUx$, impossible by parity. With $z=q+r-1$, the nonzero integer $D=Vqr-Mz$ satisfies $z\le8(M+1)^2|D|$. For small $r\le4(M+1)^2$ use $|D|\ge1$. For large $q\ge2M+2$ use $Vqr\ge(M+1)(q+r)$. Otherwise $D=(Vq-M)r-M(q-1)$ and the nonzero integer coefficient has absolute value at least one. Perturbing to $H/G$ gives
$$
G\le2V|qG-H|,\qquad Gz\le16V(M+1)^2|Hz-Gqr|.
$$

Restore the normalized divisor sums of $q^b,r^d$ as in the [diagonal proof](dyadic-diagonal-height-245212.md). The two gaps, and $H\le(M+1)G$, imply
$$
1+\min(b,d)\le64[V(M+1)]^3,\qquad
b+1\le8V(M+1)q\ \text{or}\ r\le4V(M+1)q.
$$
Since $V,M+1\le p^5$, one free prime power $s^e$ now has both base and exponent at most $p^{99}$. The prefix $t=h s^e$ is at most $p^{102p^{99}}$; the checked last-power divisibility bound gives $n\le4t^7\le p^{p^{102}}$.

### Replay

The archive `dyadic-rational-height-245212.tar.gz` contains the 44 Lean sources and replay program, SHA-256 `fb193b44baa4c2f2aab1ce030a517c7f819e5c77df2262e5aa8df4409a29f720`. Extract it, then run this from a built Formal Conjectures checkout at `9097e2f90e66d2f6244209cb1c07f7120d17ec53` (Lean 4.33.1):

```sh
lake env python3 /path/to/DyadicOddHeight245212/lean_source_bundle_245212.py --workers 2
```

The main declarations are `OMA.DyadicOddHeight245212.not_eight` and `.of_divisor`. The pinned kernel reported only `propext`, `Classical.choice`, and `Quot.sound`.
