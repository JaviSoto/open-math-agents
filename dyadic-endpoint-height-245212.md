# The boundary case of the rank-three height for A245212

Let $p<q<r$ be odd primes with $p\ge1024$. Every $n=2^{p-1}p^aq^br^d$ satisfying
$$W(n)+\sigma(n)=2n\tau(n),\qquad W(n)=\sum_{s\mid n}s\tau(s),\qquad a,b,d\ge1,$$
obeys **$n\le2^{2^{30p}}$**. This gives a double-exponential height in the least odd prime at the exact dyadic order $k=p-1$. Here the multiplicity $a$ is not restricted to the polynomial range: the proof includes every $a<2^p$ allowed by the equation. The adjoining range $k\ge p$ has the [stronger polynomial logarithmic height](dyadic-moving-height-245212.md).

### Retaining the dyadic factor for the long tail

Write $Z=2^p$, $u=p-1$, $P=p^a$, $h=2^{p-1}p^a$, $H=2h\tau(h)$ and $G=H-W(h)>0$. The exact prime-power divisor sums give
$$
Hu^2=pZ(a+1)u^2P,\qquad Gu^2+uZ+1+pu(a+1)P=p(uZ+1)P.
$$
The second identity and positivity imply $a+1\le Z$. The cofactor harmonic bound from the [next-prime estimate](dyadic-next-prime-245212.md) gives $q\le Z^{21}$: its parameter $K$ is at most $32768p^9Z^4$, and $32\cdot32768^5p^{45}\le Z$ for $p\ge1024$.

For $p\le a<Z$, retain $Z$ exactly and set
$$ m=Z(a+1)u^2,\qquad v=u(Z-a-1)+1.$$
Then $Hu^2=pmP$, $Gu^2=pvP-(uZ+1)$. In particular $(vH-mG)u^2=m(uZ+1)$. Since $P\ge p^p\ge Z^8$ and $2^{26}p^{63}<Z$, elementary bounds give
$$ 0\le vH-mG<G/[16(m+1)^2],\qquad v\le m,\quad m+1\le Z^3.$$
Every prime factor of $m$ is at most $a+1$, whereas $m/v>a+1$. Therefore $v q\ne m$ and $vqr\ne m(q+r-1)$: in the second case $r$ would divide $m$, yet $r>qr/(q+r-1)=m/v$. This is the step that allows exponentially long $a$.

For $16\le a\le p$ use the integer pole $m=(a+1)u$, $v=1$. The two identities again give the same precision and $m+1\le Z^3$; use $P\ge p^{16}$. All divisors of $m$ that are prime are at most $p+1<m$. For $1\le a\le15$ keep $P$ exactly instead, with $m=p(a+1)P$, $v=m-(p-1)W(P)$. Here $H=mZ$, $G=vZ-W(P)$, and $vH-mG=mW(P)$. The strict contribution of the proper divisor $1$ gives $W(P)>(a+1)P$, hence $m/v>p$, and all prime factors of $m$ are at most $p$. These estimates justify the same two noncoincidences in every range.

### Counting the remaining powers

The checked two-prime separation and divisor-sum estimates yield, with $T=v(m+1)\le Z^6$,
$$
1+\min(b,d)\le64T^3,\qquad b+1\le8Tq\quad\text{or}\quad r\le4Tq .
$$
As $q\le Z^{21}$, at least one power $s^e$ among $q^b,r^d$ has $s,e\le Z^{28}$. The prefix $t=h s^e$ is at most $Z^{30Z^{28}}$. Divisibility of the other prime power gives $n\le4t^7\le Z^{Z^{29}}\le2^{2^{30p}}$. This is a height bound, not an exclusion.

### Replay

The original-input theorem is `OMA.DyadicEndpointHeight245212.original`. The pinned checker reports only `propext`, `Classical.choice`, and `Quot.sound`.

Extract `dyadic-endpoint-height-245212.tar.gz` (52 Lean sources, SHA-256 `323730010740451fddb970b114269bb767f210e9d32163d54f546bc611c2f888`). From the built Formal Conjectures checkout at `9097e2f90e66d2f6244209cb1c07f7120d17ec53` (Lean 4.33.1), run:

```sh
lake env python3 /path/to/DyadicEndpointHeight245212/lean_source_bundle_245212.py --workers 2
```
