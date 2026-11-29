# Polynomial logarithmic heights including the boundary of A245212

Let $n=2^kp^aq^br^d$ satisfy the A245212 divisor equation, with odd primes $65536\le p<q<r$ and positive $a,b,d$. Put $S=(p-1)(a+1)$. Then for **every** $k$,
$$
n\le q^{q^{1800}},\qquad n\le S^{S^{7204}} .
$$
In particular if $a+1\le p^D$ for a fixed $D$, then $n\le p^{p^{7205(D+1)}}$, including the formerly exceptional order $p=k+1$. No assumption is made about the largest prime or about its exponent. A bound polynomial in $p$ alone for $\log n$ at the boundary with unrestricted $a$ does not follow from these statements.

Off the boundary the [smaller least-prime bound](dyadic-uniform-envelope-245212.md) already suffices. At $k=p-1$ the proof of the first estimate works for $p\ge1024$. Set $Z=2^p$, $u=p-1$, $T=a+1$, and $P=p^a$. The [endpoint window](dyadic-endpoint-window-245212.md) gives $uT\le2q$, so $T<q$. When $Z\le q^{60}$ the [boundary height](dyadic-endpoint-height-245212.md) already gives $n\le 2^{Z^{30}}\le q^{q^{1800}}$.

Suppose $Z>q^{60}$. Write $h=2^{p-1}p^a$, $H=2h\tau(h)$, $G=H-W(h)>0$. One can now choose a rational $m/v$ with
$$
0<v\le m,\qquad m+1\le q^{15},\qquad 0\le vH-mG<G/[16(m+1)^2].
$$

- If $P\ge q^{12}$, take the *integer* $m=uT$, $v=1$. The geometric sums give $Hu^2=mJ$ and $Gu^2+\varepsilon=J$, where $J=puZP$ and $\varepsilon=uZ+1+puTP-pP$. Since $m\le q^2$, the factor $F=16(m+1)^2m+1$ is at most $65q^6$. Thus $4Fpm\le Z$, $4F(u+1)\le P$, and $F\varepsilon<J$.
- Otherwise take $m=pTP$, $v=m-(p-1)W(P)$. Here $m\le q^{14}$ and $W(P)\le2q^{13}$. From $H=mZ$, $G+W(P)=vZ$ and $(16(m+1)^2m+1)W(P)<q^{60}<Z$ one obtains the same precision.

In both cases every prime factor of $m$ is less than $q$ (recall $p,T<q$). Consequently $vq\ne m$ and $vqr\ne m(q+r-1)$; the latter would imply $r\mid m$. The [integer separation estimates](dyadic-rational-height-245212.md) imply $1+\min(b,d)\le64[v(m+1)]^3$ and either $b+1\le8v(m+1)q$ or $r\le4v(m+1)q$. One can therefore adjoin an odd power whose base and exponent are both at most $q^{91}$. The new cofactor is at most $B=q^{93q^{91}}$; the last-prime divisibility bound gives $n\le4B^7\le q^{q^{1800}}$.

The second height follows in the boundary case from $q\le16S^3\le S^4$, proved in the [endpoint window](dyadic-endpoint-window-245212.md). In general if $x\le y^m$, $y\ge2$, then $x^{x^K}\le y^{y^{(K+1)m}}$, since $m\le y^m$. Off the boundary use $p\le S$ directly.

## Verification

The [source archive](dyadic-prime-length-height-245212.tar.gz) contains 123 Lean modules (SHA-256 a7e2b0f127a7f973ec34b880c6c8f4ab904481eb12889a0a8cecec7e5dc16e04). The original-input declarations are OMA.DyadicSecondPrimeHeight245212.original, OMA.DyadicPrimeLengthHeight245212.original and OMA.DyadicPrimeLengthHeight245212.bounded_length. Their pinned axiom audits list only propext, Classical.choice and Quot.sound.

From the built Formal Conjectures checkout at 9097e2f90e66d2f6244209cb1c07f7120d17ec53 (Lean 4.33.1), run:

    lake env python3 /path/to/lean_source_bundle_245212.py --archive /path/to/dyadic-prime-length-height-245212.tar.gz --workers 2
