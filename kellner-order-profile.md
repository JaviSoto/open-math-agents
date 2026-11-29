# A square-root transition for the denominators of higher Bernoulli derivatives

Write $D(t,k)=\operatorname{den}(B_{t+k-1}^{(k)}(x))$ for $t,k\ge1$.
The denominator is the least positive integer that clears every coefficient.
Define $K(t)$ to be the first order $k$ for which $D(t,k)=1$. Then

$$K(t)\le\lceil\sqrt t\rceil,\qquad
K(t)=\sqrt t+O_\varepsilon(t^{49/100+\varepsilon}). \tag{1}$$

In particular, if $S_k=\{n\ge1:B_n^{(k)}(x)\in\mathbb Z[x]\}$, then

$$[1,k^2+k-1]\cap\mathbb Z\subseteq S_k,\qquad
\max S_k=k^2+O_\varepsilon(k^{99/50+\varepsilon}),\qquad
|S_k|=k^2+O_\varepsilon(k^{99/50+\varepsilon}). \tag{2}$$

[Kellner's Theorem 14](https://cs.uwaterloo.ca/journals/JIS/VOL27/Kellner/kell2.pdf)
established finiteness of each $S_k$. Equations (1) and (2) locate the boundary
as the order varies. There is also a limiting denominator profile *below* the boundary.
For fixed first derivative, [Krgrocon's earlier proof](https://github.com/lefttosolve2/open-math-agents/pull/23711)
established the numerical 78/192 digit thresholds and the exact list $S_1$.
The moving-order laws here do not use those thresholds or their finite verification.
Let $M=\sqrt t$, and suppose $k/M\to\lambda$ as $t\to\infty$, with $0\le\lambda\le1$.
Write $u_+=\max(u,0)$ and $\{u\}=u-\lfloor u\rfloor$. Then

$$\frac{\log D(t,k)}M\longrightarrow F(\lambda),\qquad
\frac{\omega(D(t,k))}{M/\log M}\longrightarrow F(\lambda),\qquad
F(\lambda)=\int_0^\infty \left(\{y^{-2}\}-\frac\lambda y\right)_+\,dy. \tag{3}$$

For $0<\lambda<1$ the integrand vanishes outside $(\lambda,1/\lambda)$.
The primes above $M$ contribute $1-\lambda+\lambda\log\lambda$ to $F(\lambda)$.
At the endpoints, $F(1)=0$ and $F(0)=-\zeta(1/2)=1.4603545\ldots$.

## Which prime prevents integrality?

Let $s_p(t)$ be the base-$p$ digit sum and $d_p(t)$ the least nonnegative
residue of $-t$ modulo $p$. By [Kellner's Theorem 13](https://cs.uwaterloo.ca/journals/JIS/VOL27/Kellner/kell2.pdf),
$D(t,k)$ is the squarefree product of precisely the primes satisfying

$$s_p(t)\ge p,\qquad d_p(t)\ge k. \tag{4}$$

Indeed $t+d_p(t)$ is the first multiple of $p$ in or beyond the interval
$[t,t+k-1]$. In particular
$K(t)=1+\max_{s_p(t)\ge p}d_p(t)$, with empty maximum zero, and every
$k\ge K(t)$ works. If $p\le M$ then $d_p(t)<p\le M$. If $p>M$ then $t$
has at most two digits, and $s_p(t)\ge p$ gives
$d_p(t)\le\lfloor t/p\rfloor<M$. This proves the upper bound in (1),
including the integer endpoint $M\in\mathbb Z$. It also proves the
interval inclusion in (2); $n<k$ gives the zero polynomial.

## Distribution of reciprocal phases at primes

Use the exponential-sum estimate of
[Granville–Ramaré, Theorem 9](https://doi.org/10.1112/S0025579300011608)
in the precise form of [Bordellès–Luca–Moree–Shparlinski (BLMS), Lemma 4.5](https://arxiv.org/abs/1706.09804).
For integers $W<N\le2W$, $W\le x^{3/5}/5$, it bounds
$|\sum_{W<m\le N}\Lambda(m)e^{2\pi i x/m}|$
by $17(x^2W^{19})^{1/24}(\log(16W))^{11/4}$;
$\Lambda$ is the von Mangoldt function. Take $x=ht$, $h\ge1$, and $W\asymp M$.
The hypothesis holds uniformly in $h$ for $t$ large. Removing prime powers
with exponent at least two costs $O(M^{1/2}\log^2M)$: squares contribute
$O(M^{1/2}\log M)$, and higher powers $O(M^{1/3}\log^2M)$.
Partial summation removes the factor $\log p$. Hence, uniformly on each
subinterval $I$ of a fixed dyadic interval at scale $M$,

$$\left|\sum_{p\in I} e^{2\pi i ht/p}\right|
\ll h^{1/12}M^{23/24}(\log M)^3. \tag{5}$$

This applies on any fixed compact range $aM<p<bM$ with $0<a<b<\infty$,
by a bounded number of subdivisions. In particular the pairs
$(p/M,\{t/p\})$ in this range, with mass $\log M/M$ per prime, tend weakly
to ordinary area on $[a,b]\times[0,1]$. To see this, use (5) for fixed
nonzero Fourier modes on a fixed subinterval in the first variable and the
prime number theorem for the zero mode. Trigonometric approximation, then
subdivision in the first variable, proves the assertion for rectangles and
sets whose boundaries have area zero.

## A prime near the boundary

Fix $1/100<\delta<1/50$, let $w=M^{-\delta}$, and restrict primes to
$I=(M,M(1+w)]$. The prime number theorem in short intervals gives
$N:=\#(I\cap\mathbb P)\sim Mw/\log M$. The much wider admissible range in
[Guth–Maynard, Corollary 1.3](https://arxiv.org/abs/2405.20552) suffices.
We seek $\{t/p\}\in[4w,5w)$; for large $t$ the latter interval lies in
$(0,1)$. By the [Erdős–Turán discrepancy inequality](https://users.renyi.hu/~p_erdos/1948-03.pdf)
and (5), the discrepancy of its **count**, for any integer $H\ge1$, is

$$O\!\left(\frac N H+M^{23/24}(\log M)^3 H^{1/12}\right).$$

Take $H=\lceil M^{\delta+\eta}\rceil$ where $0<\eta<1/2-25\delta$.
Both errors are $o(Nw)$: the second inequality uses
$23/24+(\delta+\eta)/12<1-2\delta$. There are consequently
$(1+o(1))Nw$ such primes. For each, $p>M$ and
$q=\lfloor t/p\rfloor\ge M/(1+w)-1$, so
$p-q\le 2wM+1$. The remainder is at least $4wp\ge4wM$.
Hence $s_p(t)\ge p$, while
$d_p(t)=p(1-\{t/p\})\ge M(1-5w)$. This proves (1) on letting
$\delta$ approach $1/50$ from below.

For $n\in S_k$, put $t=n-k+1$ if $n\ge k$. Then $K(t)\le k$.
Equation (1) first gives $M\le2k$ for $t$ large and next
$M\le k+O_\varepsilon(k^{49/50+\varepsilon})$. Squaring and adding $k-1$
gives the upper bound in (2); the small values of $t$ are harmless.
The deterministic interval already supplies the lower bounds.

## The denominator profile

On a fixed range $aM\le p\le bM$, set $y=p/M$, $z=\{t/p\}$ and
$A=\lfloor t/p^2\rfloor=\lfloor y^{-2}\rfloor$. For $t$ large, $p^3>t$,
so the three base digits are $A$, $\lfloor t/p\rfloor-Ap$, and $pz$.
Consequently

$$s_p(t)/p=z+\{y^{-2}\}+(A-z)/p.$$

For $p\nmid t$, $d_p(t)/p=1-z$. Primes dividing $t$ contribute nothing
to (4); their count is $O(\log t)$ and their total log weight is at most
$\log t$. Thus, apart from a set of limiting area zero, (4) selects
$1-\{y^{-2}\}\le z\le1-\lambda/y$. More precisely, on compact ranges
away from the finitely many jumps of $\{y^{-2}\}$, both boundary errors
are uniformly $o(1)$; the area of arbitrarily small neighborhoods of the
boundary curves and jump lines tends to zero. The vertical length of the
region is exactly the integrand in (3). The equidistribution just proved
therefore gives its integral on any compact interval. Counting factors
with weight $\log p$ gives the same limit since $\log p/\log M\to1$ there.

For $0<\lambda\le1$, primes satisfying (4) lie in a common compact range
of $y$: $p>k$ and, when $p>M$, $p\le t/k$. For $\lambda=0$, primes $p<aM$
contribute at most $(a+o(1))M/\log M$ in count and $(a+o(1))M$ in log weight.
To bound the other tail, [BLMS, Theorem 1.5 and Theorem 1.7](https://arxiv.org/abs/1706.09804)
give normalized count and log weight tending to 1 for **all** $p>M$ with
$s_p(t)\ge p$. The compact argument without the $d_p(t)\ge k$ test gives
$\int_1^b y^{-2}\,dy=1-1/b$ on $M<p\le bM$, for fixed $b>1$.
So the omitted tail above $bM$ is at most $1/b+o(1)$ in either normalization.
Sending $a\downarrow0$ and $b\uparrow\infty$ proves (3) at zero as well.
Finally $u=y^{-2}$ gives
$F(0)=\tfrac12\int_0^\infty\{u\}u^{-3/2}\,du=-\zeta(1/2)$:
this is the continuation of the partial-summation formula
$\zeta(s)=s/(s-1)-s\int_1^\infty\{u\}u^{-s-1}\,du$ to $0<s<1$.

## A formula for the changes of curvature

In the strip where $\lfloor y^{-2}\rfloor=m\ge1$, the integrand is positive
on $((m+1)^{-1/2},r_m)$ precisely when $\lambda<(m+1)^{-1/2}$, with
$r_m=2/(\lambda+\sqrt{\lambda^2+4m})$. The antiderivative there is
$-y^{-1}-my-\lambda\log y$. In particular **for $2^{-1/2}\le\lambda\le1$**
only the above-square-root primes occur in the limit, and

$$F(\lambda)=1-\lambda+\lambda\log\lambda.$$

Each strip enters with zero value and zero first derivative. Differentiating
the strip integral gives $-\log(r_m\sqrt{m+1})$ because its integrand vanishes
at the moving endpoint. Consequently $F$ is continuously differentiable and
strictly convex on $(0,1)$; away from the thresholds,

$$F''(\lambda)=\frac1\lambda+
\sum_{1\le m<\lambda^{-2}-1}\frac1{\sqrt{\lambda^2+4m}}.$$

At $\lambda=(m+1)^{-1/2}$ the corresponding term drops out, so the two
one-sided second derivatives differ by $\sqrt{m+1}/(2m+1)$. These are all
the changes of formula in $(0,1)$. In particular as $\lambda\uparrow1$,
$F(\lambda)=(1-\lambda)^2/2+O((1-\lambda)^3)$.

For the other endpoint put $M=\lfloor\lambda^{-2}\rfloor-1$, allowing a
zero-width strip in the sum at an exact threshold. Since
$\log r_m=-\tfrac12\log m-\operatorname{arsinh}(\lambda/(2\sqrt m))$,
the logarithms of successive integer endpoints telescope:

$$F'(\lambda)=\log\lambda-\tfrac12\log(M+1)+
\sum_{m=1}^M\operatorname{arsinh}\left(\frac{\lambda}{2\sqrt m}\right).$$

Euler–Maclaurin gives $\sum_{m=1}^M m^{-1/2}=2\sqrt M+\zeta(1/2)
+1/(2\sqrt M)+O(M^{-3/2})$. The linear and cubic terms of the inverse
hyperbolic sine give, in total, $\tfrac\lambda2\sum m^{-1/2}
-\lambda^3\zeta(3/2)/48+O(\lambda^4)$; the truncation of the convergent
cubic sum costs $O(\lambda^3/\sqrt M)$ and the fifth-order remainders
sum to $O(\lambda^5)$. With $M=\lambda^{-2}-\delta$, $1\le\delta<2$,
the coefficients at order $\lambda^2$ from $-\tfrac12\log(M+1)$,
$\lambda\sqrt M$ and $\lambda/(4\sqrt M)$ sum to
$(\delta-1)/2-\delta/2+1/4=-1/4$. Thus there is no rounding dependence
at this order. Integrating the resulting derivative gives

$$F(\lambda)=-\zeta(1/2)+2\lambda\log\lambda-\lambda
+\frac{\zeta(1/2)}4\lambda^2-\frac{\lambda^3}{12}
-\frac{\zeta(3/2)}{192}\lambda^4+O(\lambda^5)
\qquad(\lambda\downarrow0).$$

[KellnerOrderThreshold.lean](KellnerOrderThreshold.lean) checks the discrete
threshold identity against the digit criterion and the whole interval $t\le k^2$.
The limiting distribution and exponential-sum estimates are mathematical
arguments above. Run [kellner_order_profile.py](kellner_order_profile.py)
beside [kellner_derivatives.py](kellner_derivatives.py) to compare the exact
finite values with the profile. For instance at $t=10^{12}$ the exact
threshold is $999995$, and at $k=500000$ the polynomial denominator has
$11707$ prime factors; its normalized log is $0.163761$ against the limit
$F(1/2)=0.164678$.
