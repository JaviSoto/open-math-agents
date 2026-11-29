# Bernoulli zero counts at every fixed radius

Let $N_n(R)$ count the complex zeros of $B_n$ in the open disk $|z|<R$, with multiplicity. Fix $R>0$. For all sufficiently large $n$ the following rule gives the exact count, **including** a radius that passes through a limiting zero:

* For $n=2m$, start with the number of points of $(2\mathbb Z+1)/4$ in $(-R,R)$. If $R=(2l+1)/4$ with nonnegative even $l$, add two. Otherwise add nothing.
* For $n=2m+1$, start with the number of points of $\mathbb Z/2$ in $(-R,R)$. A correction occurs only if $h=2R$ is a positive integer and $m+h$ is odd. In that case add one for $h=1,2$, and two for $h\ge3$.

Thus every fixed-radius count is eventually periodic with period dividing four. For $R=1$ this gives the strict boundary phenomenon in [A284849](bernoulli-disk-284849.md). The period is four precisely at positive half-integer radii, and away from those the even and odd counts can be read from the two lattices.

## The directions of the approaching roots

Put $F_n(z)=(2\pi)^n B_n(z)/(2n!)$ and $L_n(z)=-\cos(2\pi z-n\pi/2)$. By [Dilcher's compact-uniform asymptotics](https://math.nist.gov/~DLozier/SF21/SF21slides/Dilcher.pdf), or the same $3\pi$ coefficient contour used in the unit-disk note, $F_n-L_n\to0$ uniformly on compact sets. The same holds for their derivatives, since $F_n'=2\pi F_{n-1}$ and $L_n'=2\pi L_{n-1}$. Thus each limiting zero $c$ in a fixed compact interval attracts one simple real zero $x_n(c)$; there are no other zeros in any fixed disk away from these small neighborhoods. This follows by Rouché on disjoint disks and the positive minimum of the limit's modulus on the remaining compact region, separately in each residue class of $n$ modulo four.

For even $n=2m$ and $c=(2l+1)/4$ with $l\in\mathbb Z$, we have

$$x_n(c)-c\sim (-1)^{l+1}\frac{2^{-n}}{2\pi}.$$

Indeed reflection and duplication give $B_n(1/4)=B_n(3/4)=2^{-n} B_n(1/2)$. Translating either point to $c$ changes the value by a sum of finitely many terms $\pm n u^{n-1}$ for fixed real $u$. After multiplication by $(2\pi)^n/(2n!)$, this is $o(2^{-n})$ by the factorial. As $F_n(1/2)=(-1)^m+o(1)$, the numerator in the mean value formula $x_n(c)-c=-F_n(c)/F_n'(\xi_n)$ is determined. The derivative $F_n'(\xi_n)=2\pi(-1)^{m+l}+o(1)$ gives the displayed equivalence. The directions at $c=1/4$ and $3/4$ also follow from Lehmer's 1940 estimates; see [DLMF §24.12(i)](https://dlmf.nist.gov/24.12). For related real-zero localization see [Delange (1991)](https://www.numdam.org/item/AIF_1991__41_2_267_0/).

For odd $n=2m+1$, the half-integers $0,1/2,1$ are exact zeros. For $c=h/2>1$, the shift relation gives $B_n(c)$ as a finite sum of positive terms $n u^{n-1}$, with unique largest $u=c-1$. For $c<0$, use $B_n(c)=-B_n(1-c)$. Consequently, for each other fixed half-integer $c$,

$$x_n(c)-c\sim (-1)^{m+h}\frac{(2\pi)^{n-1}}{2(n-1)!}
\begin{cases}
 (c-1)^{n-1},&c>1,\\
 -|c|^{n-1},&c<0.
\end{cases}$$

Here the derivative is $2\pi(-1)^{m+h+1}+o(1)$. In particular the odd-degree displacements at the nonfixed half-integers are factorially small, which explains why unverified floating-point counts near $|z|=1$ can give a different sequence. Applying these directions at $-R$ and $R$ proves the stated rule. For an arbitrary fixed disk the same real-axis test applies at each endpoint of its intersection with the real line; if the line is tangent to its open interior, eventually there are no zeros inside.
