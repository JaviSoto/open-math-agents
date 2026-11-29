# Equal alternating harmonic segments and the exact formula for A262136

Write $S(j,k)=\sum_{i=j}^k(-1)^i/i$, with $1\le j\le k$. We prove the classification proposed by Zhi-Wei Sun in September 2015, [A262136, part (i)](https://oeis.org/A262136/internal), and the resulting formula for every term of the sequence. The [registered LeftToSolve statement](https://lefttosolve.com/api/problems/oeis-a262136) also includes Sun's part (ii), for arithmetic progressions and higher powers; that question is separate.

**Theorem.** Use the canonical intervals $[1,1]$ and $[j,k]$ with $2\le j\le k$. Two different canonical intervals have equal fractional parts exactly in these cases. Writing $K=j(j+1)$:

| $j$ | First interval | Second interval |
|---|---|---|
| odd, $j>1$ | $[j,K]$ | $[j+2,K-1]$ |
| even, $j\ge2$ | $[j,j+1]$ | $[K,K]$ |
| even, $j\ge2$ | $[j,K-1]$ | $[j+2,K]$ |

In each row the sums are equal as rational numbers. In particular, for every $N>1$, the number of different fractional parts over **all** intervals in $[1,N]$ is

$$
\frac{N(N-1)}2+2
-\left\lfloor\frac{\sqrt{4N+1}-1}{2}\right\rfloor
-\left\lfloor\frac{\sqrt{4N+1}-1}{4}\right\rfloor.
$$

The proof consists of a large-prime obstruction, a rational approximation with explicit error for each parity, and an exhaustive check below 4096. The same [replay script](alternating_harmonic_cert.py) checks the polynomial inequalities and the finite cases with exact integer or rational arithmetic. This is a computer-assisted mathematical proof; no complete Lean formalization is claimed here.

## Two short disjoint blocks

For $a,h\ge1$ put $F_h(a)=\sum_{i=0}^{h-1}(-1)^i/(a+i)$. Always $0<F_h(a)\le1/a$. For odd $h$, $F_h(a)\ge1/(a+h-1)$; for $h=2m$,

$$F_{2m}(a)=\sum_{i=0}^{m-1}\frac{1}{(a+2i)(a+2i+1)}.$$

The only integral canonical sum is $S(1,1)=-1$. All others lie in $[-1/3,1/2]$, so equal fractional parts imply equal sums. Cancel the overlap of two such intervals. A single surviving block cannot sum to zero. Two surviving blocks $[a,b],[c,t]$ satisfy $2\le a\le b<c\le t$ and

$$F_u(a)=F_v(c),\qquad u=b-a+1,\quad v=t-c+1.$$

The earlier length $u=2m$ is even, since an odd earlier block has magnitude at least $1/b>1/c$. Put $L=1/F_u(a)=1/F_v(c)$.

We need

$$c>v,\qquad v\le\sqrt{2t},\qquad u\le 2\sqrt{2t},\qquad
a>u\ \Longrightarrow\ u\le\sqrt{2t}.\tag{1}$$

Indeed a prime dividing only one denominator cannot cancel in the equality. A prime $p$ dividing exactly two denominators $ip,jp$ must have $p^2\le2t$: otherwise $i,j<p/2$ are distinct and $\pm1/i\pm1/j\not\equiv0\bmod p$. If $c\le v$, Bertrand's postulate gives a prime in $(t/2,t]$ occurring only in the later block. If both blocks start above their lengths, apply Sylvester–Schur to the **longer** block: its product has a prime factor exceeding both lengths, so meeting at most one term of each. ([Erdős and Niven, p. 249](https://www.renyi.hu/~p_erdos/1946-10.pdf) give the theorem in exactly this form and use a related argument for ordinary positive harmonic sums.) If $a\le u$ and $v<b/2$, Bertrand gives $b/2<p\le b$ in the earlier block and at most once later, hence $v<b/2\le\sqrt{2t}$. If $a\le u$ and $v\ge b/2$, Sylvester–Schur on the later block gives $p>v$ and $p>b/2$, hence $v\le\sqrt{2t}$ and $u\le b\le2v$. This proves (1).

## Reciprocal approximations

For an **even** block of length $2m$ at $a$, write

$$s=m^2,\quad Y=(a-\tfrac12)(a+2m-\tfrac12),\quad
Q=\frac{Y+3/4}{m}=\frac{a(a+2m-1)-m+1}{m},\quad L_e=1/F_{2m}(a).$$

For an **odd** block of length $2n+1$ at $c$, put

$$s=(n+\tfrac12)^2,\quad x=c+n,\quad Y=x^2-s,\quad R=n(n+1),\quad L_o=1/F_{2n+1}(c).$$

We use these two uniform bounds:

$$
\begin{aligned}
Y\ge8s,\;m\ge1&:\quad
\left|(L_e-Q)L_e-(1-1/m^2)\right|<16/Y;\\
Y\ge s^2+4,\; n\ge1&:\quad
\left|x(x-L_o)+x/L_o-1-R\right|<16/Y.
\end{aligned}\tag{2}
$$

When $n=0$ the second expression is identically zero. Here are the derivation and reproducible coefficient certificate for (2). Starting with $\int_0^\infty e^{-z t}\,dt=1/z$ and summing the finite geometric progression gives

$$ F_h(a)=\frac12\int_0^\infty
\left(e^{-(a-1/2)t}-(-1)^h e^{-(a+h-1/2)t}\right)\operatorname{sech}(t/2)\,dt.$$

The exponential factor in parentheses is positive. On $w\ge0$, bound $\operatorname{sech}w$ above by $P_4=1-w^2/2+5w^4/24$ and below by $P_6=P_4-61w^6/720$. To see this, multiply the respective polynomials by $\cosh w$. Through the truncation degree the product agrees with 1. At all higher degrees in $P_4\cosh$, the fourth-order contribution dominates the second-order subtraction; for $P_6\cosh$, the sixth-order subtraction dominates the fourth-order term and the second-order subtraction dominates the constant contribution. This follows directly by comparing adjacent factorials.

Let $B=64Y^6$ and let $H$ equal $YF/m$ in the even case, $YF/x$ in the odd case. The moments $\int_0^\infty t^j e^{-z t}dt=j!/z^{j+1}$ give $A_-/B\le H\le A_+/B$, where

$$
A_+=\sum_{r=1,3,5}k_r W_rY^{7-r},\qquad A_-=A_+-61W_7,\qquad
(k_1,k_3,k_5)=(64,-16,20).
$$

For the even block sum over odd $j$, and for the odd block over even $j$, in

$$W_r=\sum_{0\le j\le r}\binom rj(Y+s)^{\lfloor(r-j)/2\rfloor}s^{\lfloor j/2\rfloor}.$$

These are just the binomial expansions of the sum or difference of the two endpoint powers: the endpoints are $\sqrt{Y+s}\pm\sqrt{s}$.

In the even case $L_e=Y/(mH)$; $E=(L_e-Q)L_e$ decreases in $H$ whenever $(4Y+3)H<8Y$. In the odd case

$$J=x(x-L_o)+x/L_o-1-R=Y-3/4-Y/H+(Y+s)H/Y$$

increases in $H>0$. Substitute the appropriate endpoint $A/B$ into each of the four inequalities in (2), multiply by its positive denominator and expand. The script also tests $A_->0$ and the upper bound on $(4Y+3)H$ used above. For even replace $s=1+u$, $Y=8s+v$; for odd replace $s=2+u$, $Y=s^2+4+v$. For each polynomial all coefficients in $u,v$ are nonnegative and the constant is positive. The expanded polynomials have respectively $104,104,28,36$ nonzero coefficients (even) and $169,169,49$ (odd). Thus these tests certify whole real orthants, not sampled values. The script gives the cleared numerators explicitly.

## No other collisions at height $t\ge4096$

By (1), $c\ge t-\sqrt{2t}\ge31t/32$ and $L\ge c$. If $a\le4m$, the dyad sum gives $L\le(a+2m)^2/m\le36m\le36\sqrt{2t}<31t/32$. Thus $a>4m$, and (1) improves to $m\le\sqrt{t/2}$. For the left even block $Y\ge8m^2$ and $Y\ge mL/2$: indeed $mL\le(a+2m-1)^2$ and $a-1/2>(a+2m-1)/2$. Consequently

$$\left|E_m-(1-1/m^2)\right|<32/(mL),\qquad E_m=(L-Q_m)L.\tag{3}$$

If the right block is even, say $v=2n$, then $n>m$: each of the first $m$ dyads at $c$ is strictly smaller than its counterpart at $a$. Here $n\le\sqrt{t/2}$, $c>4n$, and (3) holds for $n$ too. Since $|E_m|,|E_n|<2$, $|Q_m-Q_n|<4/L$. The rationals $Q_m,Q_n$ have denominators dividing $m,n$. Also

$$\frac{L}{m^2},\ \frac{L}{mn}\ \ge\frac{c^2}{n^3}
\ge (31/32)^2\,2\sqrt{2t}>160,$$

where $L\ge c^2/n$ follows from the dyad sum. Thus $Q_m=Q_n$, so $E_m=E_n$ and (3) implies

$$\frac{3}{4m^3}\le\frac1{m^2}-\frac1{n^2}<\frac{64}{mL}.$$

This would give $L/m^2<256/3$, a contradiction.

Suppose the right block is odd, $v=2n+1$. Put $x=c+n$, $R=n(n+1)$. By (1), $x\ge2n^2+n+1$ and $R<x$. If $n\ge1$, this also gives $x\ge (n+1/2)^2+7/4$, hence $Y=x^2-(n+1/2)^2\ge s^2+4$ and $Y\ge x^2/2$. Thus $|J|<32/x^2$, also valid for $n=0$ when $J=0$. As $c\le L\le t$, we have $|x/L-1|\le n/c$ and $x/L<2$. The identity

$$
x(x-Q_m)=R+1-1/m^2+J+(x/L)\big[E_m-(1-1/m^2)\big]-(x/L-1)/m^2
$$

is crucial: the two larger corrections from the odd block cancel. After multiplication by $m^2$, the absolute error from $R+1-1/m^2$ is less than

$$
32m^2/x^2+64m/L+n/c
\le\frac{16(32/31)^2}{t}+\frac{65(32/31)}{\sqrt{2t}}<1.
$$

If $m\ge2$ this is impossible: $x(x-Q_m)$ is an integral multiple of $1/m$, and $R+1-1/m^2$ has distance at least $1/m^2$ from every such multiple. If $m=1$, then $L=Q_1=a(a+1)$, and the same strict inequality between integers gives $x(x-L)=R$. Since $0\le R<x$, this forces $R=0$, $n=0$ and $c=a(a+1)$.

## Finite verification and count

For $t\le4095$ both lengths are at most $\lfloor\sqrt{8\cdot4095}\rfloor=180$. The verifier forms every such block with indices $2,\ldots,4095$. It computes its normalized magnitude $F$ modulo $2^{61}-1$ with exact modular inverses, sorts, and tests every disjoint pair in each equal-residue group. Every rational equality survives this map. Among 720,810 blocks there are precisely 62 disjoint equal-residue pairs, $[a,a+1]$ against the singleton $a(a+1)$ for $2\le a\le63$. Each is a rational identity.

Finally restore the signs. The dyad has signed sum $(-1)^a/[a(a+1)]$, and the singleton $K=a(a+1)$ has sign $+$. For even $a$ the signs agree, so the original intervals can be the disjoint blocks themselves or the two crossing intervals with the gap restored; for odd $a$ the signs are opposite, so the original intervals must be the hull and the gap. This gives exactly the three rows in the theorem. No interval belongs to two rows: for a given left endpoint $j\ge5$, the ends of pairs inherited from $j-2$ are between $j+2$ and $j(j+1)-2$, distinct from the possible ends $j$, $j+1$, $j(j+1)-1$ and $j(j+1)$ of the other rows. The cases $j=2,3,4$ follow directly from the table; for $j=4$ the only inherited end is $6$. Each pair therefore removes one value. Intervals $[1,k]$ for $k\ge2$ have the same fractional parts as $[2,k]$. There are $1+N(N-1)/2$ canonical intervals. Put $h=\lfloor(\sqrt{4N+1}-1)/2\rfloor$. For $N>1$, exactly $h-1$ starts $2\le j\le h$ contribute a pair, and the $\lfloor h/2\rfloor$ even starts contribute a second pair. This proves the formula.

**Replay:** run the following command from the directory containing the script:

~~~sh
uv run --with sympy python alternating_harmonic_cert.py
~~~

The source of the conjecture and the elementary collision are Zhi-Wei Sun's [OEIS entry](https://oeis.org/A262136). The use of a large prime in two reciprocal blocks follows the strategy of [Erdős–Niven (1946)](https://www.renyi.hu/~p_erdos/1946-10.pdf); their uniqueness theorem concerns ordinary, positive harmonic sums and does not imply the alternating classification.
