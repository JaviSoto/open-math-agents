# When negative-index Fibonacci magnitudes finally increase

Fix an even $k\ge2$. Normalize the $k$-step Fibonacci sequence by
$F_{-k+2}=\cdots=F_0=0$, $F_1=1$ and $F_n=\sum_{j=1}^kF_{n-j}$
for all integers $n$. Let $D_k$ be the last $n\ge0$ for which
$|F_{-(n+1)}|\le |F_{-n}|$.

**Theorem.** $D_k<60k^3$. Consequently, if $n>m>0$ and
$F_{-n}=\pm F_{-m}$, then $n<60k^3+k$. Moreover
$$
\lim_{\substack{k\to\infty\\2\mid k}}\frac{D_k}{k^3}
=x_*,\qquad 0.5589234798<x_*<0.5589234799 .
$$
This is the sharp time for eventual strict monotonicity, not a claim that the *last equality* occurs at that time. The description of $x_*$ below involves a heat kernel on the circle.

[Pethő–Szalay, Theorem 1.1](https://doi.org/10.15446/recolma.v56n2.108374), give an explicit much larger bound for this same negative-index collision problem, and [Pethő, Theorem 5.1](https://arxiv.org/abs/2008.10899), determines the order-four solutions. The distinct problem of determining all zeros was treated by [García, Gómez and Luca](https://doi.org/10.1016/j.jnt.2023.10.017); our exact computations track all repeated absolute values. The proof uses the [sharp root localization and modulus estimates](multinacci-angles.md).

## Positive recurrence and an exact finite test

Set $B_n=(-1)^{n+1}F_{-n}$ for $n\ge0$. Subtracting consecutive recurrences gives $F_m=2F_{m-1}-F_{m-k-1}$. As $k$ is even, this implies
$$
B_0=\cdots=B_{k-2}=0,\quad B_{k-1}=B_k=1,\qquad
B_n=2B_{n-k}+B_{n-k-1}\quad(n\ge k+1).
$$
To get both ones from the original normalization, apply the order-$k$ recurrence at $1$ and then $0$. Thus $B_n=|F_{-n}|$. The first differences obey the same positive recurrence wherever both adjacent terms do. Once $k+1$ successive terms exceed all their predecessors strictly, strict increase continues forever: the corresponding first differences are positive and propagate inductively. This supplies an integer-only certificate for all repetitions at any specified even order.

In each row below $n$ ranges over the **positive** subscripts of $F_{-n}$. Unlisted nonzero magnitudes occur at most once. The complete zero index sets are printed by the same script.

| $k$ | all nonzero repeated magnitudes and their complete index sets | last nonincrease $D_k$ |
|---:|---|---:|
| 4 | $1:\{3,4,9,14\}$; $8:\{12,15\}$ | 38 |
| 6 | $1:\{5,6,13,20,27,34\}$; $8:\{18,23\}$; $32:\{32,35\}$ | 132 |
| 8 | $1:\{7,8,17,26,35,44,53,62\}$; $8:\{24,31\}$; $32:\{42,47\}$; $128:\{63,78\}$; $84480:\{99,110\}$ | 316 |
| 10 | $1:\{9,10,21,32,43,54,65,76,87,98\}$; $8:\{30,39\}$; $32:\{52,59\}$; $128:\{79,96\}$; $256:\{70,89\}$; $2816:\{91,100\}$; $84480:\{123,136\}$ | 620 |

## Uniform cubic cutoff

Use the [Dresden–Du Binet formula](https://cs.uwaterloo.ca/journals/JIS/VOL17/Dresden/dresden6.html), which extends to all integer indices by the reversible recurrence:
$$
B_n=\sum_{\alpha} c_\alpha\lambda_\alpha^n,\qquad
\lambda_\alpha=-1/\alpha,\qquad
c_\alpha=-\frac{\alpha-1}{\alpha((k+1)\alpha-2k)} .
$$
Here $\alpha$ runs over the roots of $P_k$. Write $-r$ for the negative real root, of least modulus, $Q=1/r$ and $c_0=c_{-r}$. Then $Q^k=2+r$, $Q-1>(\log2)/k>1/(2k)$ and $c_0=(1+r)/(r(2k+(k+1)r))>1/(4k)$. For the other inner roots $\alpha$ we have $\rho=|\alpha|\ge3^{-1/k}>1/2$, $1-\rho\le(\log3)/k$, $|c_\alpha|\le4/(k-1)\le8/k$. For the positive root $\beta$, $\beta>3/2$ by evaluating $(z-1)P_k$ there; $\beta^k>(3/2)^k\ge k$ and $2-\beta=\beta^{-k}$. Hence $2-(k+1)(2-\beta)\ge\beta-1$ and $|c_\beta|\le1$.

On the upper semicircle index the inner roots by their slot distance $j\ge1$ from the slot $-1$. If $\alpha=\rho e^{i\theta}$ and $d=\pi-\theta$, the sector bound gives
$$
\frac{(2j-1/6)\pi}{k}<d<\frac{(2j+1/6)\pi}{k}.
$$
Section 4 of the root note gives
$$
\log(\rho/r)\ge\rho-r\ge\frac{1-\cos d}{32k}
\ge\frac{j^2}{5k^3},\qquad
|\lambda_\alpha-1|\le\frac{1-\rho+d}{\rho}\le\frac{18j}{k}.
$$
The first constant uses $(2-1/6)^2/16>1/5$. The estimates also hold for the conjugates.

Compare the terms of $B_{n+1}-B_n$ with its positive dominant term $c_0(Q-1)Q^n$. The sum of relative absolute errors is at most
$$
2304\sum_{j\ge1}j\,e^{-nj^2/(5k^3)}+16k^2(2/3)^n.
$$
For $n\ge60k^3$ its first part is at most $2304e^{-12}/(1-e^{-12})^2<1/4$; the second is also $<1/4$, using $n\ge4k+24$, $(2/3)^4<1/4$ and $k^2\le4^k$. Thus all differences there are positive. If $m<60k^3$, move $m$ forward by multiples of $k$ to the range $[60k^3,60k^3+k-1]$. Each such step does not decrease $B_m$, by positivity of the recurrence (at $m=0$, use $B_k\ge B_0$). All $n\ge60k^3+k$ strictly exceed this whole range. This proves the claimed bound on both indices of every collision.

## Why the sharp constant is a heat-kernel time

Set
$$
K_x(y)=\sum_{j\in\mathbb Z}e^{-4\pi^2xj^2/9}e^{-2\pi ijy},\qquad
H_x(y)=(\log3)K_x(y)+\partial_y K_x(y),\qquad x>0.
$$
Both series and all derivatives converge uniformly when $x$ stays away from zero. The convolution semigroup identity and the positive periodized-Gaussian formula for $K_x$ imply that $\min_y H_x(y)$ is strictly increasing in $x$: convolution with $K_{x_2-x_1}$ strictly raises the minimum of the nonconstant continuous function $H_{x_1}$, as its first Fourier coefficient is nonzero. The minimum depends continuously on $x$. The sign check below brackets its unique zero $x_*$. This $x_*$ controls the last nonincrease.

For the computation, retain the *actual* drift of the root curve. Write $\epsilon=1/k$ and let $s_k(t)$ be the small solution
$$
s=-\epsilon\mathrm{Log}(2-e^{it}e^s)
$$
from the root note. Near $t=\pi$, $s_k(\pi)$ is real, $s_k'(\pi)$ purely imaginary and $s_k''(\pi)$ real. From its uniform analytic expansion,
$$
s_k'(\pi)=O(k^{-1}),\qquad
s_k''(\pi)=\frac{2}{9k}+O(k^{-2}),\qquad
\sup_t|s_k'''(t)|=O(k^{-1}).
$$
Put $v_k=(1+\Im s_k'(\pi))/k\sim1/k$. For any fixed $j\in\mathbb Z$, the root with label angle $\pi+2\pi j/k$ has $\lambda_j/Q$ equal to
$$
\exp\!\left(-2\pi ijv_k-
  \tfrac12 s_k''(\pi)(2\pi j/k)^2+O_j(k^{-4})\right).
$$
This follows by Taylor expansion of $-2\pi ij/k-s_k(\pi+2\pi j/k)+s_k(\pi)$. For those fixed $j$, $c_j/c_0\to1$, $k(Q-1)\to\log3$, and $k(\lambda_j-1)\to\log3-2\pi ij$. In particular the coefficients of the **first difference**, not just the magnitudes, have a limit.

Let $k$ tend to infinity through even integers, with $n/k^3\to x>0$ and $nv_k\bmod1\to y$ on the unit circle. The preceding expansion gives, including $j=0$,
$$
\frac{k(B_{n+1}-B_n)}{c_0 Q^n}\longrightarrow H_x(y).
$$
Indeed each fixed summand has the asserted phase and Gaussian limit. For $n/k^3\ge x/2$ the other inner summands are majorized by $576|j|e^{-xj^2/10}$ for $j\ne0$ using the finite bounds in the preceding section (with each conjugate counted separately). The positive-root summand is $O(k^2(2/3)^n)$. Dominated convergence gives the result for every such subsequence. In particular there is no need to assume the approximate phase $n/k$ has the right drift over $O(k^3)$ steps.

For $x<x_*$ choose a phase with $H_x(y)<0$. Among $\lfloor xk^3\rfloor,\ldots,\lfloor xk^3\rfloor+\lceil1/v_k\rceil$ the phases $nv_k\bmod1$ are a mesh of size at most $v_k$ on the circle. We can approach $y$ without changing the limit $n/k^3\to x$. Thus there is a strict decrease there for all sufficiently large even $k$, proving $\liminf D_k/k^3\ge x_*$. For $x>x_*$ there is no nonincrease with $n/k^3\in[x,60]$ for large even $k$: otherwise take a convergent subsequence in both time and phase and the difference limit is strictly positive. The explicit cutoff disposes of the rest, giving the matching upper limit.

## Reproducible arithmetic and interval bounds

[The script](multinacci_negative.py) enumerates the exact integer recurrence until $k+1$ successive strict records. At the positive endpoint of the claimed $x_*$ interval it also proves $H_x(y)>0$ over the entire period using 75 dyadic intervals, and witnesses $H_x(0.27716016)<0$ at the negative endpoint. It includes the tail and second-derivative bounds used in its interval Taylor test. For $j\ge6$ the successive polynomial prefactors for derivatives through order two grow by at most $(7/6)^3<2$.

~~~sh
python3 multinacci_negative.py 4 6 8 10
# With python-flint installed:
python3 multinacci_negative.py --heat
~~~

The complete cutoff/limit proof above is ordinary analysis; the finite samples and the ten-decimal interval use reproducible exact or outward-rounded arithmetic.
