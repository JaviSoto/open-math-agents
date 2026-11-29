# The highest zeros of a Bernoulli polynomial

Let $H_n=\max\{\Im z:B_n(z)=0\}$. Let $\xi/\sqrt2$ be the upper member of the rightmost conjugate pair of zeros of $\operatorname{erfc}$. Then
\[
 2\pi H_n=n-1.9159908576\ldots\sqrt n-1.7536198019\ldots
           -1.7080529606\ldots/\sqrt n+O(n^{-1}).
\]
For all sufficiently large $n$, exactly two zeros attain this height. They are simple and reflect into one another across $\Re z=1/2$.

More generally, **each** fixed zero $\xi$ of $\operatorname{erfc}(\xi/\sqrt2)$ selects a Bernoulli zero in the upper cusp. In coordinates $w=-2\pi i(z-\tfrac12)$ its position is
\[
 w=n+\xi\sqrt n+\frac{\xi^2-1}{3}
       +\frac{\xi(\xi^2-7+6\pi^2)}{36\sqrt n}+O_\xi(n^{-1}).       \tag{1}
\]
All zeros in a bounded window of $(w-n)/\sqrt n$ are accounted for locally, with multiplicity (as usual, take window boundaries free of limiting zeros). The $\pi^2$ term distinguishes the Bernoulli polynomial from the neighboring Taylor section of the exponential.

The linearly scaled zero attractor belongs to the general theory of [Boyer and Goh](https://arxiv.org/abs/0809.1266). [Barbero, Salas and Villaseñor](https://arxiv.org/abs/1903.08540) give integral representations and fixed-parameter asymptotic expansions for rescaled Appell polynomials, including the Bernoulli case. We use [Nemes and Olde Daalhuis, Theorem 1.1](https://doi.org/10.1090/mcom/3391), for the incomplete-gamma transition and derive the Bernoulli correction and the localization needed for the maximum.

## Exact polynomial and global localization

Put $F_n(w)=(-2\pi i)^nB_n(\tfrac12+iw/(2\pi))/n!$. Its generating function in $t$ is
\[
 A(t)e^{wt},\qquad A(t)=\frac{\pi t}{\sin\pi t}
       =\frac1{1-t}+\frac1{1+t}+R(t),                              \tag{2}
\]
where $R$ is analytic in $|t|<2$. Define $b_n=w^n/n!$, $v=n/w$, $f_j=(n)_j/n^j$ for $0\le j\le n$ (falling factorial), and $f_j=0$ thereafter. Set $S_n(y)=\sum_{j\ge0}f_j y^j$. Coefficient extraction in (2) gives exactly
\[
 F_n/b_n=S_n(v)+S_n(-v)+\sum_{j\ge0} R_j f_jv^j.
\]
For fixed $C>0$, on $\Re w\ge n-C\sqrt n$ we have $\Re v\ge0$ and $|v|\le1+O_C(n^{-1/2})$. The last sum is $R(v)+O_C(n^{-1})$: $|1-f_j|\le j(j-1)/(2n)$ by the product inequality, and $R_j$ decay geometrically.

We need two elementary estimates for $|y|\le1+K/\sqrt n$:
\[
 S_n(y)=\frac1{1-y}
       +O_K\!\left(\frac1{\sqrt n|1-y|^2}\right)\ (y\ne1),\qquad
 S_n(y)=\frac1{1-y}+O_{K,\epsilon}(n^{-1})\ (|1-y|\ge\epsilon).    \tag{3}
\]
For the forward difference $\Delta f_j=f_{j+1}-f_j$, the successive differences are
\[
 -jf_j/n,\quad
 (j(j+1)/n^2-1/n)f_j,\quad
 ((3j+2)/n^2-j(j+1)(j+2)/n^3)f_j.
\]
The weighted sums of the absolute second and third differences are respectively $O_K(n^{-1/2})$ and $O_K(n^{-1})$: use $f_j|y|^j\le\exp(Kj/\sqrt n-j(j-1)/(2n))$ and sum Gaussian moments. Twice or three times apply $(1-y)\sum f_jy^j=f_0+y\sum(\Delta f_j)y^j$, noting $\Delta f_0=0$ and $\Delta^2 f_0=-1/n$. This proves (3).

For the term $S_n(-v)$ the second bound applies since $|1+v|\ge1$. For $v\ne1$ this gives
\[
 F_n/b_n=A(v)+O_C\!\left(n^{-1}+\frac1{\sqrt n|1-v|^2}\right).
\]
The function $(1-v)A(v)$ has no zero on the compact right half-disk $|v|\le1.1$ (at $v=0,1$ take the removable values). Thus, at any zero with $\Re w\ge n-C\sqrt n$, $|1-v|=O_C(n^{-1/2})$, and
\[
                         |w-n|=O_C(\sqrt n).                         \tag{4}
\]
This excludes zeros at comparable or greater height lying far to either side of the transition window.

## The transition and its Bernoulli correction

Write $w=n+\sqrt n\,x$, with $x$ in a fixed complex compact set. Splitting off $t/(1-t)$ in (2) gives the exponential section $E_{n-1}(w)=\sum_{k=0}^{n-1} w^k/k!$. The rest, divided by $b_n$, equals $1+S_n(-v)+R(v)+O(n^{-1})$ and hence
\[
 A(v)-\frac v{1-v}+O(n^{-1})
       =\frac{\pi^2}{6}(1-v)+O((1-v)^2+n^{-1})
       =\frac{\pi^2x}{6\sqrt n}+O(n^{-1}).
\]
These expressions extend across $v=1$. With $\phi(x)=e^{-x^2/2}/\sqrt{2\pi}$, Stirling gives $e^{-w}b_n=\phi(x)/\sqrt n+O(n^{-1})$. The exact relation $e^{-w}E_{n-1}(w)=Q(n,w)$ and the cited incomplete-gamma expansion yield
\[
 e^{-w}F_n(w)=\tfrac12\operatorname{erfc}(x/\sqrt2)+
 \phi(x)\left(\frac{C_0(x)}{\sqrt n}+
 \frac{C_1(x)+\pi^2x/6}{n}\right)+O(n^{-3/2}),
\]
where $C_0=(x^2-1)/3$ and $C_1=x^5/18-11x^3/36+x/12$. This is locally uniform for complex $x$. The leading derivative is $-\phi(x)$ and never vanishes. Rouché's theorem exhausts each bounded window as stated. Taylor expansion at a limiting zero gives the two corrections $a=C_0(\xi)$ and $b=C_1(\xi)+\pi^2\xi/6+aC_0'(\xi)-\xi a^2/2$, exactly (1). For example, uniformity on a slightly larger disk gives derivative control by Cauchy's formula; the $O(n^{-3/2})$ residual in $x$ translates to $O(n^{-1})$ error in $w$.

## Selecting the rightmost pair

The first complementary-error-function zeros were computed by [Fettis, Caslin and Cramer](https://doi.org/10.2307/2005630); see [DLMF Table 7.13.2](https://dlmf.nist.gov/7.13#T2) for the conversion to $\operatorname{erfc}$. The table orders the zeros by modulus. The following independent check selects by real part.

For $\Re z>0$, $e^{z^2}\operatorname{erfc}z=\pi^{-1}\int_{\mathbb R} e^{-t^2}/(z+it)\,dt$ has positive real part. The identity follows by Fourier-transforming the Gaussian and integrating $e^{-zu}$ on the positive half-line. On the imaginary axis $\Re\operatorname{erfc}z=1$. Suppose $-11/8\le\Re z<0$ and $\operatorname{erfc}z=0$. Then
\[
 2\sqrt\pi\,e^{z^2}=\int_0^\infty e^{zt}e^{-t^2/4}\,dt.
\]
Two integrations by parts give a lower bound $(1-1/|z|)/|z|$ for the modulus of the integral; indeed the $L^1$ norm of the second derivative of $e^{-t^2/4}$ is $\sqrt{2/e}<1$. If $r=|z|\ge3$, this implies $1-1/r\le2\sqrt\pi r\exp(2(11/8)^2-r^2)$, already false at $r=3$, with the right hand side decreasing. Thus all roots of the rightmost strip lie in the rectangle $[-11/8,0]\times[-3,3]$.

The [interval calculation](bernoulli_cusp.py) subdivides its boundary into 45 oriented segments. On each segment the entire image under $\operatorname{erfc}$ and both point representatives of the endpoints lie in one coordinate open half-plane. The image curve and the polygon of representatives therefore have equal winding. The sum of signed quadrant changes is $8$, or two zeros counting multiplicities. The script separately isolates one above the axis, at $\xi/\sqrt2\simeq-1.3548101281+1.9914668428i$; conjugation gives the other. Equivalently, this small rectangle count can be replaced by the ordering and the first two moduli in the DLMF table together with the preceding radius-$3$ exclusion. Now apply (4), for example with $C=2$: the known first pair has $\Re w\ge n-2\sqrt n$ eventually. Every challenger has bounded $x$ and hence a limiting normal zero. By the strict gap to the remaining real parts ($\sqrt2\cdot11/8>1.915991$), only the first pair can attain the maximum. Since $F_n$ has real coefficients, their heights agree exactly.

The same script isolates the corresponding **actual Bernoulli roots** by a contraction, independent of (1). The bound $|F_n''(w)|=|F_{n-2}(w)|\le2e^{|w|}$ follows from (2), whose coefficients are 1 in degree zero, zero in odd degrees, and $2(1-2^{1-2j})\zeta(2j)<2$ in degree $2j\ge2$. At degrees 128, 256, 512, 1024 and 2048, the errors in (1) in the $w$ coordinate are below $0.111,0.056,0.028,0.014,0.0067$, respectively. Run `python bernoulli_cusp.py 128 256 512 1024 2048` with python-flint installed. The asymptotic proof specifies no finite cutoff beyond which these two roots are highest.
