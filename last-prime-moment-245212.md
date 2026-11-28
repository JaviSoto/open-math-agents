# A polynomial bound on the largest of three coprime prime-power extensions

Fix a positive cofactor $h$, and let $p<q<r$ be primes not dividing $h$.
Suppose A245212 equals the divisor sum at $h p^a q^b r^c$, where the
three exponents are positive. Write $A=W(h)$, $S=\sigma(h)$,
$u=p-1$, $v=q-1$, $U=a+1$, $V=b+1$ and $t=c+1$. Set
$$F=p(uU-1),\quad G=q(vV-1),\quad L=u^2v^2UVt,$$
$$I=AtF-Suvp,\qquad J=AtG-Suvq,\qquad K=At+Suv.$$
If $I,J\ge0$ then
$$r-1\le(4A+S)L\,[4(I+J+K+1)+1]^3.$$
The two signs hold as soon as $U\ge q$ and $V\ge p$, regardless of
$h$ or the last exponent. Indeed $A\ge S$ by termwise comparison of
divisor sums. The height is polynomial in $U,V,t,p,q,A,S$. In
particular, for fixed $h,p,q$ the largest prime cannot grow faster
than a polynomial in the three exponent lengths in this region.

Here is the reason the full sizes of $p^a$ and $q^b$ disappear.
For each prime $z$ and exponent $d$ put
$Y_z=\sigma(z^d)/((d+1)z^d)$ and $X_z=1+(1-Y_z)/(z-1)$. Then
$A X_pX_qX_r+S Y_pY_qY_r=2h\tau(h)=H$.
The difference $D=H-A X_pX_q-SY_pY_q/t$ is strictly positive and
$D(r-1)\le4A+S$. This follows from $X_r>1$, $Y_r\ge1/t$, and the
upper bound $1/(r-1)$ for each of $X_r-1$ and $Y_r-1/t$.

Put $P=p^a$ and $Q=q^b$. Exactly,
$$DLPQ=C PQ-IP-JQ-K,\qquad C=HL-AtFG-Suvpq.$$
For example, $X_p=(FP+1)/(u^2UP)$ and $Y_p=(pP-1)/(uUP)$.
When $I,J\ge0$, the right hand side is a positive integer and the
[positive bilinear gap lemma](PositiveBilinearGap245212.lean) gives
$PQ\le[4(I+J+K+1)+1]^3DLPQ$. Cancel $PQ$ to obtain the result.
This leaves open what happens for the short-exponent configurations
where one of $I,J$ is negative.

The original-input declarations are `OMA.LastPrimeMoment245212.original`
(coefficient signs) and `OMA.LastPrimeMoment245212.of_long` (lengths).
To regenerate the standalone source in the research workspace:

~~~sh
python3 last_prime_moment_source_245212.py LastPrimeMomentResearch245212.lean
~~~

From the pinned Lean 4.33.1 Formal Conjectures checkout, run
`lake env lean -j 1 -DElab.async=false /path/to/LastPrimeMomentResearch245212.lean`.
The 37,232-byte standalone, SHA-256
`c58e16adda0134d84b6f27cb9fff12b30c85d4302ffdb12363e319b9057e0242`,
passed in 30.94 seconds, peaking at 1,036 MiB. Both original-input theorems
use only `propext`, `Classical.choice` and `Quot.sound`.
