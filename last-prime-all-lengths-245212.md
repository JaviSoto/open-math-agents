# Last-prime height for all exponent lengths

This is a mathematical extension of the [Lean-verified positive-coefficient
bound](last-prime-moment-245212.md). The [linear gap estimate](OnePrimeLinearGap245212.lean)
below was checked in Lean; the full extension in this note is an analytical proof.

Keep the notation of that result: $h\ge1$, $p<q<r$ are primes coprime to
$h$, $n=h p^a q^b r^c$ satisfies the divisor equality, and $a,b,c\ge1$.
Write $U=a+1,V=b+1,t=c+1$, $A=W(h)$ and $S=\sigma(h)$. The positive
coefficient case has the height
$$H_+=(4A+S)L\,[4(\max(I,0)+\max(J,0)+K+1)+1]^3$$
with the explicit $I,J,K,L$ of the preceding note. Define constants
depending only on the *fixed input* $h,p,q$ (in fact $p$ can be omitted):
$$M=2Aq^{q+1},\qquad Z=q^{\,4(Mq+1)},\qquad H_-=3Mq^3 Z.$$
Then **without conditions on the three exponents**,
$$r-1\ \le\ \max\{H_+,\,H_- \max(U,V)\}.$$
The short-exponent constant is intentionally coarse. It is explicit
and independent of the three exponents, but does not give a practical
enumeration for large $q$. For fixed $h,p,q$ the displayed expression
is polynomial in the three exponent lengths.

**Proof.** The preceding theorem covers $I,J\ge0$. If a coefficient is
negative, let $s$ denote the base in that coefficient, $e$ its exponent,
and $w$ the other base. Put $u=s-1$ and $v=w-1$. Since $A\ge S>0$,
negativity implies
$$t(u(e+1)-1)< uv.$$
Here $u(e+1)-1\ge u$, and also $u(e+1)-1\ge ue$. Thus $t<v$ and
$te<v$, so $t\le q$ and $e+1\le q$. Keep $h'=h s^e$ exact. Set
$A'=W(h')$, $S'=\sigma(h')$, $H'=2h'\tau(h')$, and let
$B$ be the exponent of $w$ plus one. Multiplicativity, $A\ge S$,
and the geometric sum bound
$$\sigma(s^e)\le2s^e,\qquad W(s^e)\le(e+1)\sigma(s^e)$$
give $A',S'\le M$.

With $X_w,Y_w$ as in the preceding note, define
$$D'=H'-A'X_w-S'Y_w/t.$$
The original equality and the elementary last-factor bounds give
$0<D'$ and $D'(r-1)\le2A'+S'\le3M$. Using $X_w=1+(1-Y_w)/v$,
one obtains the exact identity
$$\lambda=tvD'=C_0+E Y_w,\qquad
C_0=t(vH'-wA'),\qquad E=tA'-vS'.$$
Both $C_0,E$ are integers and $|E|\le Mq$. Also
$$\frac1B\le Y_w=\frac{w^{B}-1}{v B w^{B-1}}\le\frac2B.$$

If $C_0=0$, positivity forces the integer $E$ to be at least one,
so $\lambda\ge1/B$. If $C_0\ne0$ and $B\ge4(Mq+1)$, then
$|EY_w|\le1/2$. The positive $\lambda$ forces $C_0\ge1$ and
therefore $\lambda\ge1/2$. Finally, if $B<4(Mq+1)$, then $w^{B-1}\le Z$.
The positive rational $\lambda$ has denominator dividing
$v B w^{B-1}$, and is consequently at least $1/(q B Z)$. This
last lower bound holds in all three cases. Combining it with
$D'(r-1)\le3M$ and $t,v\le q$ gives
$$r-1\le3M\,t v\,q B Z\le H_-B.$$
Since $B$ is either $U$ or $V$, this completes the proof.
