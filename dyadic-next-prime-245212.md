# The next odd prime, uniformly in the number of remaining prime factors

Let $n=2^k p^a m$ satisfy the [A245212 equation](https://oeis.org/A245212)
$W(n)+\sigma(n)=2n\tau(n)$, where $W(v)=\sum_{d\mid v}d\tau(d)$.
Assume $p$ is an odd prime, $a\ge1$, $m>1$, and $m$ is coprime to
$2^kp^a$. Let $s$ be the number of **distinct** prime factors of $m$
and $q$ the smallest one.

* If $p\ge13$ and $p\ne k+1$, then $q\le s p^{87}$. The bound doesn't
  depend on $a$, on the complementary exponents or on the size of $n$.
* On the side $p\ge k+2$ the sharper bound
  **$q(p-k-1)\le8s(k+1)(p-1)$** holds for every odd $p$. In particular
  $q\le16s(k+1)$ if $p\ge2k+1$ and $p\ge k+2$.
* When $p\le k+1$ there is a separate, directly evaluable bound
  $q\le16sK^5$. Put $u=p-1$, $U=p[(a+1)u-1]$ and
  $$K=(k+1)(a+1)u^2[4(k+U+u+2)+1]^3.$$
  This includes $p=k+1$. There the exponent can be bounded above
  by $2^p-1$ using the [staircase](dyadic-prime-staircase-245212.md).

The two-sided result applies with any chosen odd prime dividing the odd
part of $n$; to bound the *next* larger prime, choose the least one.
The exponent 87 is a coarse uniform simplification of the displayed
integer expression, not a fitted exponent. No primality or solution
search is involved.

### The two positive integer differences

Write $h=2^kp^a$, $A=W(h)$, $S=\sigma(h)$, $H=2h\tau(h)$,
$G=H-A$ and $C=\tau(m)$. The complementary divisor sum gives
$E=GC-S>0$ and $qE\le sHC$.
Set $Z=2^{k+1}$, $P=p^a$ and $T=(k+1)(a+1)$. Exact local identities give
$$H=TZP,\quad u^2 A=(kZ+1)(UP+1),\quad
  u^2 S=(Z-1)u(pP-1).$$
The integer separation used earlier on $G$ says that if
$D ZP=R+I Z+J P+J_0$ with $R>0$ and all terms nonnegative integers,
then $ZP\le [4(I+J+J_0+1)+1]^3 R$. It gives $H\le K G$ directly.

Here it can also be applied to $E$, with residual $u^2 E$ and the
three coefficients $Ck-u$, $CU-pu$, $C+u$ respectively. They are
nonnegative since $k\ge p-1$ and $U\ge pu$. The coefficient of $ZP$
is $C(Tu^2-kU)-pu$; it is positive by the same identity. Scaling the
three error coefficients by $C$ bounds the second multiplier by $C^3$
times the first one used in $K$. Hence $H\le K C^3 E$.
If $C\ge2K$, then $GC\le2E$ because $S\le H\le KG$. This gives
$q\le2sK$. Otherwise $qE\le sHC\le sK C^4E$ and $q\le16sK^5$.
For $p\le k$, the staircase gives $k<2p$ and $a\le p$.
The integer inequalities $K\le16384p^{13}\le p^{17}$ for $p\ge13$
give the first-side bound.

### Above the boundary

Write $Z=2^{k+1}$, $A_0=kZ+1$, $S_0=Z-1$,
$D=S_0(p-1)-A_0=Z(p-k-1)-p$ and $T_1=(a+1)p^a$.
For $p\ge k+2$, $D>0$ and $Z(p-k-1)\le4D$.
This follows from $4(k+2)\le3\cdot2^{k+1}$ for $k\ge1$, then
increasing $p$; $k=0$ follows from $p\ge3$.
The exact odd-prime identity
$(p-1)W(p^a)+\sigma(p^a)=pT_1$ gives
$$(p-1)G=D T_1+A_0\sigma(p^a),\qquad
  (p-1)(G-S)=D[T_1-\sigma(p^a)]\ge0.$$
Thus $S\le G$. Since $C\ge2$, the harmonic inequality implies
$qG\le2sH$. Combining this with $H=(k+1)Z T_1$ and the first
identity yields $q(p-k-1)\le8s(k+1)(p-1)$.

### Replay

`dyadic-next-prime-245212.tar.gz` contains all 17 local Lean sources
and the replay script, SHA-256
`843d9c4b06190ef14230367038cb2756d73c2c064db01cfddaea59b896cff2be`.
From a built Formal Conjectures checkout at
`9097e2f90e66d2f6244209cb1c07f7120d17ec53`, run after extracting:

```sh
lake env python3 /path/to/DyadicNextUpper245212/lean_source_bundle_245212.py --workers 2
```

`OMA.DyadicNextPrime245212.original` gives the explicit lower-side
formula, `OMA.DyadicNextUpper245212.upper` gives the sharper upper-side
bound, and `OMA.DyadicNextUpper245212.away` joins both. Each passed the
pinned kernel with only `propext`, `Classical.choice` and `Quot.sound`.
