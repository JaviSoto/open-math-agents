# A uniform logarithmic height for A245212 when the dyadic exponent reaches the least odd prime

Let $p<q<r$ be odd primes. If $p\ge1024$, $k\ge p$, and $a,b,d\ge1$, then any solution $n=2^kp^aq^br^d$ of $W(n)+\sigma(n)=2n\tau(n)$ satisfies
$$
n\le p^{p^{128}},\qquad W(n)=\sum_{s\mid n}s\tau(s).
$$
In particular $\log n\le p^{128}\log p$. This applies to every positive multiplicity $a$ and every residue class of $k$. It does not establish that this range contains no solutions.

### Why primality rules out both exact coincidences

Write $h=2^kp^a$, $H=2h\tau(h)$, $G=H-W(h)$. Earlier [estimates](dyadic-next-prime-245212.md) from the same divisor equation imply $G>0$, $k<2p$, $a\le p$ and $q\le p^{88}$. We approximate $H/G$ by a positive fraction $m/v$ whose numerator has no prime factor exceeding $k+1$, but whose value is larger than $k+1$. Reduction to lowest terms is unnecessary.

Suppose $q=m/v$. Then $q$ divides $m$, so $q\le k+1$, a contradiction. Now suppose $qr/(q+r-1)=m/v$. The larger prime $r$ does not divide $q+r-1$, since its residue is $q-1\in[1,r-1]$. Hence $r\mid m$ and $r\le k+1$. But $qr/(q+r-1)<r$. This rules out the second coincidence as well, without a parity hypothesis on the numerator.

### Two approximations

For $a\ge16$, set $u=p-1$, $Z=2^{k+1}$, $P=p^a$ and
$$
m=(k+1)(a+1)u^2,\quad U=p((a+1)u-1),\quad v=m-kU.
$$
Then $Hu^2=mZP$, $Gu^2=vZP-(UP+kZ+1)$, and $U>(a+1)u^2$ because $a(p-1)>1$. This proves $m>(k+1)v$. All prime factors of $m$ are at most $k+1$. The [two-power estimate](dyadic-rational-height-245212.md) gives $v>0$ and
$$
0\le vH-mG<G/[16(m+1)^2].
$$

For $1\le a\le15$, retain the entire first odd prime power and write
$$
U=W(p^a),\quad m=(k+1)(a+1)p^a,\quad v=m-kU.
$$
Now $H=mZ$ and $G=vZ-U$. The strict inequality $U>(a+1)p^a$ follows from the contribution of $1$ in addition to the top divisor. Again $m>(k+1)v>0$ and every prime divisor of $m$ is at most $k+1$. This time $vH-mG=mU$ exactly. The bounds $m\le32p^{16}$ and $U\le32p^{15}$ give
$$
16(m+1)^2mU+U\le2^{26}p^{63}<2^p\le Z .
$$
The middle inequality holds at 1024 and propagates by $(p+1)^{63}\le2p^{63}$; the proof works entirely with integers. This proves the same precision estimate as in the first range.

### Restoring the two outstanding powers

In both cases $m+1\le p^{17}$ and $v\le m$. Apply the integer separation and exact divisor identities in the [rational-height proof](dyadic-rational-height-245212.md). Writing $T=v(m+1)$ yields
$$
1+\min(b,d)\le64T^3,\qquad b+1\le8Tq\quad\hbox{or}\quad r\le4Tq.
$$
Since $T\le p^{34}$ and $q\le p^{88}$, either $q^b$ or $r^d$ has both its base and exponent at most $p^{125}$. Multiplying that power by $h$ gives a prefix $t\le p^{128p^{125}}$. The last-power divisibility estimate gives $n\le4t^7\le p^{p^{128}}$.

### Replay

The main declaration is `OMA.DyadicMovingHeight245212.original`. Its three new source modules separate the primality argument, the exact treatment of short multiplicities, and the passage to the original integer. The checked axioms are `propext`, `Classical.choice`, and `Quot.sound`.

Extract `dyadic-moving-height-245212.tar.gz` (47 Lean source files, SHA-256 `e86ad6dd0cd506adb48aa702a9e793877d9024a5d822f400d1205456b105cde1`). From a built Formal Conjectures checkout at `9097e2f90e66d2f6244209cb1c07f7120d17ec53` with Lean 4.33.1, run:

```sh
lake env python3 /path/to/DyadicMovingHeight245212/lean_source_bundle_245212.py --workers 2
```
