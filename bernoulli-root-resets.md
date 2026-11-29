# Why the lowest complex Bernoulli root resets about every 5.22 degrees

In 2017 [Mamuka Jibladze asked on MathOverflow](https://mathoverflow.net/questions/270258/roots-of-bernoulli-polynomials-a-pattern) why the nonreal zero of $B_n$ closest to the real axis draws short, almost horizontal curves when joined in steps of five. In that discussion Wolfgang observed that the height usually rises, drops every five or six degrees, and asked for the constant he estimated at $5.2$. Alexey Ustinov and Richard Stanley pointed to the count of real roots and the known limiting curve. Here is a formula at the scale of the individual nonreal roots that gives the mean gap:

$$\boxed{\quad\left(\frac14-\frac1{2\pi e}\right)^{-1}=5.223291303225\ldots \quad}$$

Let $y_n$ be the smallest **positive imaginary part** of a zero of $B_n$. A drop at degree $n$ means $y_n<y_{n-1}$. Every sufficiently late gap between drops has length five or six, and the number of drops up to degree $N$ is

$$D(N)=\alpha N-\frac{\log N}{4\pi e}+O(1),\qquad \alpha=\frac14-\frac1{2\pi e}.$$

The limiting proportions of gaps of length five and six are respectively $6-1/\alpha=0.7767087\ldots$ and $1/\alpha-5=0.2232913\ldots$. On a subsequence of degrees in **steps of five**, the height usually decreases instead, and the exceptional upward jumps eventually come 23 or 24 five-steps apart.

## The height as a function of one phase

Use $s=2\pi e$, $u_n=(n+\tfrac12\log n)/s$, $m_n=\lfloor u_n\rfloor$, and $A=s/(\sqrt{2\pi}(e^s-1))$. Define, for $y>0$,

$$S(y)=\frac{\cos(sy)}{\cosh(2\pi y)}-i\,\frac{\sin(sy)}{\sinh(2\pi y)},\qquad
h(y)=\frac{\log(2/|S(y)|)}{s}-\frac{\arg S(y)}{2\pi}.$$

Use the continuous argument starting at $\arg S(0)=-\arctan(e)$; the limiting value $S(0)=1-ie$ defines $h(0)$. The function $h$ is strictly increasing onto $[h(0),\infty)$. Put $Y(v)=h^{-1}(h(0)+v)$ for $0\le v\le1$ and

$$\phi_n=\left\{\frac n4-u_n+\frac{\log A}{s}-h(0)\right\}.$$

For every $\varepsilon>0$, as $n\to\infty$ with $\varepsilon\le\phi_n\le1-\varepsilon$,

$$ y_n=Y(\phi_n)+o(1). \tag{1}$$

Thus the height increases with phase, then returns almost to zero when the phase wraps. The phase increment tends to $\alpha=0.1914501685\ldots$. In steps of five it drifts *backward* by $1-5\alpha=0.0427491576\ldots$ modulo one. That small backward drift explains the slowly descending strands seen in the plot.

**Derivation.** On any subsequence where $n\bmod4=j$ and $\{u_n\}\to t$, [the complex endpoint limit](bernoulli-nonreal-transition.md) has zero equation

$$a e^{sw}=2\cos(2\pi w-j\pi/2),\qquad a=A e^{-st}.$$

At $w=x+iy$ with $y>0$, the cosine has the same argument as $e^{isy}$ precisely when

$$2\pi x-j\pi/2=\arg S(y)\pmod{2\pi}.$$

Indeed equating the real and imaginary parts determines the cosine and sine of the real angle to be respectively $\Re S(y)/|S(y)|$ and $\Im S(y)/|S(y)|$. The modulus of the complex cosine is then $1/|S(y)|$. Positive heights are therefore exactly the solutions of

$$ h(y)=\frac{\log a}{s}+\frac j4+\ell,\qquad \ell\in\mathbb Z. \tag{2}$$

To see strict monotonicity, put $x=\arg S(y)/(2\pi)$ and take a local logarithm $f(w)=\log(2\cos(2\pi w))-sw$. Along this curve its imaginary part is constant modulo $2\pi$, and its real part is $s h(y)$. The derivative satisfies

$$\Im f'(x+iy)=-2\pi\,\frac{\sinh(4\pi y)}{\cosh(4\pi y)+\cos(4\pi x)}<0.$$

Implicit differentiation gives $d\Re f/dy=-|f'|^2/\Im f'>0$. At infinity, $S(y)=2e^{-2\pi y}e^{-isy}(1+o(1))$ and its continuous argument equals $-sy+O(1)$; this also follows from $\Re(e^{isy}S(y))>0$. Thus $h(y)\to\infty$. When the phase is nonzero, (2) says the **least** positive height is $Y(\phi)$. In that case all real zeros of the limit function are simple: a multiple real zero would have $\tan(2\pi x-j\pi/2)=-e$ with positive cosine, giving precisely the endpoint equation $\phi=0$.

## Why this selects the globally lowest root

The endpoint limit controls bounded $w=z-m_n$. We show that it captures all nonreal zeros in any fixed-height strip $|\Im z|\le K$, up to reflection $z\mapsto1-z$. Choose the representative with $\Re z\ge1/2$. The nonreal-disk lower bound already proved in the companion note gives $\Re z\ge u_n-O_K(1)$ for all such zeros. On the other side, every root satisfies $|z|<n$ for $n\ge1$: the coefficient of $z^{n-j}$ has magnitude at most $4(n/(2\pi))^j$ for $j\ge1$, by the usual even Bernoulli number formula and $B_1=-1/2$. For $|z|\ge n$ the sum of all lower-order terms divided by $|z|^n$ is at most $4/(2\pi-1)<1$.

If some sequence of zeros had $\Re z-u_n\to+\infty$, write $m=\lfloor\Re z\rfloor$, $w=z-m$. Pass to a subsequence with $w$ converging and $(n-1)/m\to\sigma$ in a compact subinterval of $(0,\infty)$, possible by the bounds just given. In the exact difference identity from the companion note the sum

$$\sum_{\ell=1}^m(1+(w-\ell)/m)^{n-1}$$

converges to $e^{\sigma w_*}/(e^\sigma-1)\ne0$ by the same geometric domination. Its prefactor $(2\pi)^n m^{n-1}/(n-1)!$ tends to infinity: its value at $m_n$ stays bounded away from zero, and

$$(n-1)\log(m/m_n)\ \ge\ (n-1)(m-m_n)/m\ \longrightarrow\ +\infty.$$

But $T_n(w)=(2\pi)^n B_n(w)/n!$ is bounded on the fixed compact set. This contradicts $B_n(z)=0$. Consequently all the candidate nonreal zeros lie in a fixed-width window about the endpoint.

Now take any subsequence with $\phi_n$ bounded away from 0 and 1, pass to convergent parameters, and apply Rouché near the lowest positive limit zero. This gives a root with height tending to $Y(\phi)$ (in particular the least heights stay bounded). Conversely any subsequential limit of the least-height zeros, after reflection in the upper half-plane by $z\mapsto1-\bar z$, is captured in this window. It cannot converge to a real zero of the limit: each such zero is simple and its small conjugation-invariant disk contains exactly one, consequently real, root of the approximating real polynomial. The limiting positive height is therefore at least $Y(\phi)$. This proves (1).

## Individual gaps, including degrees near the discontinuity

Write $\Phi_n=\alpha n-\log(n)/(2s)+c$ for the phase before taking the fractional part. Set $v_n=h(y_n)-h(0)$, which preserves the ordering of heights. Along any subsequence whose phases tend to the boundary of $[0,1]$, the only possible limits of $v_n$ are **zero and one**. Indeed, pass to converging parameters in the local model. Its positive heights are now exactly $Y(1),h^{-1}(h(0)+2),\ldots$. Rouché at the first of these bounds the least height from above. The fixed-width localization above captures every candidate: a limit of positive heights is either zero or a positive height of the model. This argument permits a pair to meet on the real axis, without needing a decision at a double zero.

Together with (1) and compactness, this gives $0\le v_n\le1+o(1)$ and $\operatorname{dist}(\Phi_n-v_n,\mathbb Z)\to0$. Choose the nearest integer $Q_n$ to $\Phi_n-v_n$. For each fixed $k\ge1$,

$$v_{n+k}-v_n=k\alpha-(Q_{n+k}-Q_n)+o(1). \tag{3}$$

The left side lies between $-1-o(1)$ and $1+o(1)$. For $k=1$ the integer increment on the right must therefore be zero or one, and the height drops exactly when it is one. Telescoping proves the asserted formula for $D(N)$ since $Q_N=\Phi_N+O(1)$. In general, when $k\alpha$ is not an integer, **every sufficiently late block of $k$ consecutive steps contains either $\lfloor k\alpha\rfloor$ or $\lceil k\alpha\rceil$ drops.** In particular $5\alpha<1<6\alpha$, so no five-step block contains two drops and no six-step block is empty. This gives the two gap lengths. Their frequencies follow from their mean $1/\alpha$.

Finally fix a residue $r$ modulo five and apply (3) to $n=5j+r$. The integer $Q_{5j+r}-j$ has drift $-\eta$, where $\eta=1-5\alpha=0.042749\ldots$. For one five-step its increment is either zero or $-1$; a height increase occurs exactly in the latter case. The same integer-window argument gives at most one increase in any sufficiently late block of 23 such steps, and at least one in any 24, since $23\eta<1<24\eta$. No irrationality hypothesis on $\pi e$ enters these assertions.

For example, the reproducible comparison uses Python with [python-flint](https://python-flint.readthedocs.io/):

    python bernoulli_root_resets.py --first 20 --limit 300

Arb's isolated complex roots give the first drops at degrees $22,27,33,38,43,48,54,59,64,69,75,80,85,90,96$. Every observed drop in degrees 21–300 agrees with a wrap of $\Phi_n$ in this finite test. The numerical sample does not enter the proof.

[BernoulliResetWindows.lean](BernoulliResetWindows.lean) verifies the integer
window, telescoping, and gap-length arguments from the phase approximation.
The analytic proof establishing that approximation is the argument above.
The [independent interval check](bernoulli_real_height_check.py) also checks
that each drop coincides with losing three real roots, as proved in the
[real-count companion](bernoulli-real-count-and-height.md).
