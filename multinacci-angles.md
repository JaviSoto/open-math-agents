# Sharp arguments and modulus gaps for the generalized Fibonacci polynomial

Let $k\ge2$ and $P_k(z)=z^k-\sum_{j=0}^{k-1}z^j$. Label the $k$th roots of unity by $\omega_h=e^{it_h}$, $t_h=2\pi h/k$, $0\le h<k$. The roots of $P_k$ have distinct labels and arguments $\theta_h\in[0,2\pi)$ satisfying

$$
|\theta_h-t_h|<\frac{\pi}{6k}.
$$

The numerator $\pi/6$ cannot be decreased uniformly in $k$. This proves the $1/k$ [open problem of Gómez and Luca (2021), p. 295](https://cmuc.karlin.mff.cuni.cz/pdf/cmuc2103/gomluc.pdf). [Alahmadi, Klurman, Luca and Shoaib (2023), Conjecture 1 and Theorem 1](https://doi.org/10.1007/s10986-023-09604-0), gave the constant $\pi$. The answer follows from the angle subtended by a circle.

A second consequence concerns **different absolute values** of the roots in the open unit disk. Every two differ by more than $1/(8k^3)$. The smallest gap, times $k^3$, tends to $4\pi^2/9$ along even $k$ and $8\pi^2/9$ along odd $k$. Both conclusions also hold for the larger-to-smaller ratio minus one (with the same lower bound and limits). [García, Gómez and Luca (2024), Theorem 1](https://doi.org/10.1016/j.indag.2023.12.002), proved the ratio exceeds $1+1/[10k^{9.6}(\pi/e)^k]$. The root next to $1$ and the gap **to the unit circle** are discussed separately below.

## 1. A contraction for each label

On the closed unit disk consider
$$
T_\omega(z)=\omega \exp[-\mathrm{Log}(2-z)/k],
$$
using the principal logarithm. It maps the disk into itself since $|2-z|\ge1$. Its derivative is $T_\omega(z)/[k(2-z)]$ and has modulus at most $1/k$. Integration on segments gives a contraction, thus a unique fixed point $z_\omega$. Distinct labels give distinct fixed points. Raising to the $k$th power gives $z_\omega^k(2-z_\omega)=1$. The only boundary fixed point is $z_1=1$: equality forces $|2-z|=|z|=1$, hence $z=1$.

Since $(z-1)P_k(z)=z^{k+1}-2z^k+1$, the $k-1$ other fixed points are roots of $P_k$. The last is a positive root $\beta_k\in(1,2)$ by $P_k(1)=1-k$ and $P_k(2)=1$. Assign it label zero. This accounts for the entire polynomial, with simple roots. Root-of-unity parameterizations from generalized binomial series are already known for the reciprocal polynomial: see [Prodinger (2019), §4](https://www.mathstat.dal.ca/FQ/Papers/57-4/prodinger07132019.pdf).

For $h\ne0$ the actual argument differs from $t_h$ by $-\arg(2-z_{\omega_h})/k$, with no wraparound because $t_h$ is at least $2\pi/k$ from either endpoint. The disk $|w-2|<1$ subtends a half-angle $\arcsin(1/2)=\pi/6$ at zero. In coordinates, $z=x+iy$ and $|z|<1$ give $(2-x)^2-3y^2>(2x-1)^2\ge0$. This proves the displayed strict bound, including $h=0$ by the positive real root.

## 2. Exact half-plane counts

No root is on the imaginary axis. On the upper semicircle, if $0<t_h<\pi$ then $\operatorname{Im}z_{\omega_h}>0$ by the sector bound, hence $-\arg(2-z_{\omega_h})>0$. In particular a label at $\pi/2$ moves to the left. A label not on the imaginary axis is at least $\pi/(2k)$ from that axis; its root stays on the same side. Conjugation gives the lower semicircle. It follows that
$$
\#\{\Re z>0\}=1+2\left\lfloor\frac{k-1}{4}\right\rfloor,\qquad
\#\{\Re z<0\}=k-1-2\left\lfloor\frac{k-1}{4}\right\rfloor .
$$
Thus the 2013 root interpretations in [A083219](https://oeis.org/A083219) and [A129756](https://oeis.org/A129756) are correct at index **$k-1$**, not $k$. For example the degree-four polynomial has three roots on the left and one on the right. The formulas defining the two OEIS sequences sum to $k+1$ at their uncompensated index $k$.

## 3. Sharp constant and the imaginary-axis remark

Write $\epsilon=1/k$, $L=\mathrm{Log}(2-\omega)$, and $z_\omega=\omega e^s$ for the disk fixed point (use $z_1=1$ in this parametrization). The defining equation is $s=-\epsilon\,\mathrm{Log}(2-\omega e^s)$. The holomorphic implicit-function theorem at $\epsilon=s=0$, uniformly on a neighborhood of the unit circle by compactness and local uniqueness, gives
$$
s=-\epsilon L-\epsilon^2\,\frac{\omega L}{2-\omega}+O(\epsilon^3).
$$
The remainder and any fixed number of its $t$-derivatives, $\omega=e^{it}$, are uniform (shrink the complex neighborhood and use Cauchy's estimates). For real $t$ and positive small $\epsilon$ the implicit branch is the disk branch: the latter has $s=-\epsilon\mathrm{Log}(2-z)$ uniformly of size $O(\epsilon)$, within the local uniqueness neighborhoods. This expansion at $\omega=1$ is for the auxiliary root $1$, not $\beta_k$.

On $[0,\pi]$ the first scaled angular correction $f(t)=-\arg(2-e^{it})$ has a unique nondegenerate maximum $\pi/6$ at $t=\pi/3$: differentiating gives $f'(t)=(2\cos t-1)/(5-4\cos t)$. There $\omega/(2-\omega)=i/\sqrt3$ and $\Re L=(\log 3)/2$. Therefore
$$
k\max_h|\theta_h-t_h|=\frac{\pi}{6}-\frac{\log 3}{2\sqrt3\,k}+O(k^{-2}).
$$
Indeed the smooth perturbed maximum lies within $O(1/k)$ of $\pi/3$, by its nondegenerate second derivative and the uniform derivative estimate. Rounding to the nearest grid point costs $O(k^{-2})$ in the scaled maximum.

The 2023 paper remarks that the angular error may be $O(k^{-2})$ near the imaginary axis. Taken literally this is false: for $4\mid k$, at $h=k/4$ the scaled displacement tends to $\arctan(1/2)>0$. Near the **negative real axis** the nearest slots do have displacement $O(k^{-2})$, because $f(\pi)=0$.

## 4. An explicit separation bound

Define $R(\theta)$ on $[0,\pi]$ by
$$
R^{-2k}=4-4R\cos\theta+R^2,\qquad 0<R\le1 .
$$
The difference of the two sides goes from $+\infty$ to a nonpositive value as $R$ goes from $0$ to $1$, and its $R$-derivative is $-2kR^{-2k-1}+4\cos\theta-2R<0$. There is exactly one solution. It obeys $R\ge3^{-1/k}\ge 1/\sqrt3$; on the interior,
$$
-R'(\theta)=\frac{2R\sin\theta}{kR^{-2k-1}-2\cos\theta+R}
             >\frac{\sin\theta}{32k}.
$$
In fact $R^{-2k-1}\le9\sqrt3$, and the denominator is positive and at most $9\sqrt3\,k+3$. The moduli of our roots at arguments $0<\theta\le\pi$ are exactly these values, in strictly decreasing order. Any two such arguments differ by $\Delta>5\pi/(3k)$, by their distinct labels. An interval of length $\Delta$ in $[0,\pi]$ has sine integral at least $1-\cos\Delta=2\sin^2(\Delta/2)\ge2(\Delta/\pi)^2$. Integration proves a gap $>25/(144k^3)>1/(8k^3)$. Differences of unequal inner moduli anywhere in the plane reduce to these by conjugation.

## 5. The smallest modulus gap

Parameterize by label angle $t$ now, not by actual argument. Let $r_k(t)=\exp(\Re s(t))$ on $[0,\pi]$ as in §3; the actual root moduli are the samples $r_k(2\pi j/k)$, $1\le j\le\lfloor k/2\rfloor$. Put
$$
a(t)=-\tfrac12\log(5-4\cos t).
$$
Uniformly with two derivatives, $r_k(t)=1+a(t)/k+O(k^{-2})$. The exact functions are even about $0$ and $\pi$ by conjugation and periodicity. In particular $r_k'(0)=r_k'(\pi)=0$. We have $a'(t)<0$ in $(0,\pi)$, $a''(0)=-2$ and $a''(\pi)=2/9$.

For large $k$, on a fixed small interval about $0$ the graph of $r_k$ is strictly concave; near $\pi$ it is strictly convex. Hence the least positive adjacent sample gap in either endpoint region is the one nearest that endpoint. Away from those regions, including their boundaries on slightly enlarged intervals, $-r_k'\ge c/k$, so such gaps are at least $2\pi c/k^2$. For bounded $x$ and $\Delta=2\pi/k$, integration of the uniform second derivative from the endpoint gives
$$
r_k(x\Delta)-r_k(0)= -\frac{x^2\Delta^2}{k}+O(k^{-4}),\qquad
r_k(\pi-x\Delta)-r_k(\pi)=\frac{x^2\Delta^2}{9k}+O(k^{-4}).
$$
The error uses $a''$ Lipschitz on the circle and $r_k'$ zero at both endpoints. The first pair of inner slots at the zero end uses $x=1,2$, giving $12\pi^2/k^3+O(k^{-4})$. The last pair at the $\pi$ end uses $x=0,1$ for even $k$ and $x=1/2,3/2$ for odd $k$. These give respectively $4\pi^2/(9k^3)+O(k^{-4})$ and $8\pi^2/(9k^3)+O(k^{-4})$; the last pair is thus the unique minimizing pair of moduli for all sufficiently large $k$. Dividing by the smaller radius $1+O(1/k)$ does not change the stated leading constants of the ratio.

The same calculation gives $1-\max_{h\ne0}|z_{\omega_h}|\sim4\pi^2/k^3$ from the first slot. This unit-circle gap and its leading constant also appear in the [November 2026 manuscript of Charmley and Konrad](https://toi-etch-flap.com/theory-of-infinity/modular-integrality-lattices-spinorial-covers-pisot-galois-kbonacci/downloads/Charmley_Konrad_2026_Modular_Generalized_Fibonacci_Synthesis.pdf). [Gómez and Luca (2026), §2.2](https://doi.org/10.1007/s40879-026-00932-2), earlier obtained the first radial expansion away from the endpoints and used the $\pi/k$ localization in an arithmetic application.

## Reproduction and scope

[MultinacciAngles.lean](MultinacciAngles.lean) states the angular theorem directly for the complex zeros of $P_k$, with angles in $[0,2\pi)$. Sections 2–5 give ordinary mathematical proofs. With Python and python-flint installed, run:

~~~sh
python3 multinacci_roots.py 3 4 5 32 127 128 1023 1024
~~~

The [script](multinacci_roots.py) uses ball arithmetic for every upper-half-plane root. After $m$ iterations from the label it adds $2k^{-m}$ to cover the distance to the exact fixed point. It checks the sectors, half-plane counts, ordering of all inner moduli and the explicit gap. For $k=1023,1024$ the minimum gaps times $k^3$ are respectively $8.75190$ and $4.37595$ (limits $8.77298$ and $4.38649$).
