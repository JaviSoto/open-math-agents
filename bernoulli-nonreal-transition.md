# The first nonreal Bernoulli zero and its transition scale

Let $B_n$ be the ordinary Bernoulli polynomial, $s=2\pi e$, and

$$u_n=\frac{n+\tfrac12\log n}{s},\qquad m_n=\lfloor u_n\rfloor,\qquad t_n=u_n-m_n.$$

The minimum modulus of a **nonreal** zero satisfies

$$\min_{B_n(z)=0,\ \Im z\ne0}|z|=u_n+O(1). \tag{1}$$

In particular there is a nonreal zero for every sufficiently large $n$. The bounded correction is on the scale of individual roots. At the positive end, the complex configurations at that scale have the following local model. If $n\bmod4=j$ and $t_n\to t\in[0,1]$, then, uniformly on compact sets of $w\in\mathbb C$,

$$\frac{(2\pi)^n}{n!}B_n(m_n+w)\ \longrightarrow\
H_{j,t}(w):=
\frac{s\,e^{-st}}{\sqrt{2\pi}(e^s-1)}e^{sw}
-i^{-j}e^{2\pi i w}-(-i)^{-j}e^{-2\pi i w}. \tag{2}$$

The zeros converge locally with multiplicity: for example, on any bounded Jordan domain whose boundary avoids the zeros on the right, the two zero counts eventually agree. The left end follows by the symmetry $B_n(1-z)=(-1)^n B_n(z)$.

## Excluding smaller nonreal zeros

Write $T_n(z)=(2\pi)^n B_n(z)/n!$ and $W_n(z)=-i^{-n}e^{2\pi i z}-(-i)^{-n}e^{-2\pi i z}$. In the coefficient formula for $t e^{zt}/(e^t-1)$, enlarge the integration circle to $|t|=s$. The four poles crossed lie at $\pm2\pi i,\pm4\pi i$. The first pair gives $W_n$ and the modulus of the second pair is at most $2^{1-n}e^{4\pi|\Im z|}$. The rest is bounded by

$$C e^{-n}\frac{e^{s|z|}}{\sqrt{1+s|z|}}. \tag{3}$$

Indeed $|t/(e^t-1)|$ is bounded on the circle, and after rotation the angular integral involves $\exp(s|z|\cos\theta)$. Use $1-\cos\theta\ge2\theta^2/\pi^2$ for $|\theta|\le\pi$ and integrate the Gaussian; the trivial integral bound handles $|z|\le1$.

Fix $\delta=1/16$. Outside radius-$\delta$ disks about the real zeros of $W_n$, its modulus is $\ge c\,e^{2\pi|\Im z|}$ for some absolute $c>0$. This follows from its periodic modulus on the bounded-height part of a fundamental strip and single-exponential dominance as $|\Im z|\to\infty$. For $|z|\le u_n-A$ the second-pair bound divided by $e^{2\pi|\Im z|}$ is $O(\exp((1/e-\log2)n+O(\log n)))=o(1)$. The right side of (3) is $O(e^{-s A})$ there for every fixed $A$, since $x\mapsto e^x/\sqrt{1+x}$ is increasing. Choose $A$ large enough, then $n$ large. There can be no zeros outside the disks in this region. Each disk meeting $|z|\le u_n-A-2\delta$ lies wholly in the region; on its boundary the same bound gives Rouché’s inequality. It contains one zero, counted with multiplicity. Conjugation fixes that zero, since it fixes the disk and $B_n$ has real coefficients. This proves the lower bound in (1).

## The local model and the matching upper bound

The difference identity $B_n(z+1)-B_n(z)=nz^{n-1}$ yields, with $m=m_n$,

$$T_n(m+w)=T_n(w)+\frac{(2\pi)^n m^{n-1}}{(n-1)!}
 \sum_{\ell=1}^m \left(1+\frac{w-\ell}{m}\right)^{n-1}.$$

On each fixed compact set $T_n-W_n\to0$ by (3) and the second-pair estimate. Also $(n-1)/m\to s$. For fixed $\ell$ the summand tends locally uniformly to $e^{s(w-\ell)}$; on $|w|\le K$ its modulus is at most $\exp((n-1)(K-\ell)/m)\le \exp((s+1)K-(s-1)\ell)$ for all large $n$. Dominated convergence gives $e^{sw}/(e^s-1)$. Finally

$$\frac{(2\pi)^n m^{n-1}}{(n-1)!}
=\frac{s}{\sqrt{2\pi}}e^{-s t_n}(1+o(1)),$$

by Stirling, because $s m=n+\tfrac12\log n-s t_n$ and $(\log n)^2/n=o(1)$. This proves (2).

Every limiting exponential polynomial in (2) has a zero in the upper half-plane. In fact write it as $a e^{sw}-b e^{-2\pi i w}-c e^{2\pi i w}$ with $a>0$ and $|b|=|c|=1$. The first two terms have zeros

$$w_h=\frac{\log(b/a)+2\pi i h}{s+2\pi i},\qquad h\in\mathbb Z.$$

For $h\to+\infty$ their imaginary parts grow without bound. On a circle about $w_h$ of any fixed sufficiently small radius, dividing by $b e^{-2\pi i w}$ leaves $e^{(s+2\pi i)(w-w_h)}-1$, bounded away from zero. On the same circle the divided third term tends to zero. Rouché gives an upper-half-plane zero. If the upper bound in (1) failed, a subsequence would have no nonreal zeros within any fixed distance of $m_n$. Pass to a further subsequence with fixed $j$ and convergent $t_n$. A small circle around a nonreal limit zero contradicts (2).

## The frequency of local complex configurations

Equation (2) can be averaged without assuming anything about the irrationality of $\pi e$. For every continuous compactly supported $\varphi:\mathbb C\to\mathbb R$ and $j=0,1,2,3$,

$$\lim_{N\to\infty}\frac4{\log N}
\sum_{\substack{1\le n\le N\\n\equiv j\ (4)}}\frac1n
\sum_{B_n(z)=0}\varphi(z-m_n)
=\int_0^1\sum_{H_{j,t}(w)=0}\varphi(w)\,dt . \tag{4}$$

Both inner sums count multiplicities. Indeed $t_n$ is logarithmically equidistributed on each of the four progressions. By Weyl's criterion one needs cancellation of modes $\exp(2\pi i h n/s)n^{i\pi h/s}$, $h\ne0$, against $1/n$. If $\exp(8\pi i h/s)\ne1$, the exponential has bounded partial sums on the progression and the consecutive differences of the remaining weight are $O_h(n^{-2})$. If $\exp(8\pi i h/s)=1$, the exponential is constant on the progression and its sum is a constant multiple of $\int_1^N x^{-1+i\pi h/s}\,dx$ plus $O_h(1)$, by the same derivative bound. That integral is bounded as well.

For completeness, compact-uniform convergence of nonzero holomorphic functions gives weak convergence of their zero-counting measures on compact sets: enclose the support in a disk with zero-free boundary and use disjoint small circles about its finitely many limit zeros. Rouché fixes their multiplicities and uniform continuity of $\varphi$ controls the test values. Thus the sum on the right of (4) is continuous in $t$ on the closed interval. Equation (2) and compactness show that the corresponding $n$th sum differs by $o(1)$ from the value at $t_n$. No identification of the two endpoints is needed for equidistribution, since a single endpoint has measure zero. This proves (4).

## Relation to earlier results

Delange studied complex Bernoulli zeros in *Sur les zéros imaginaires des polynômes de Bernoulli*, C. R. Acad. Sci. Paris 304 (1987), 147–150; see the [bibliographic record](https://zbmath.org/3981250). Dilcher obtained explicit zero-free regions, and Mangual described the limiting curves in the coordinate $z/n$ in [Uniform convergence behavior of the Bernoulli polynomials](https://arxiv.org/abs/math/0703452). [Boyer and Goh](https://arxiv.org/abs/0809.1266) give the general Appell-polynomial theory of such zero attractors. For **real** zeros, the same logarithmic scale in the largest real zero is classical; see [Delange](https://www.numdam.org/item/AIF_1991__41_2_267_0/) and [Efimov](https://arxiv.org/abs/math/0606361). Here the quantity in (1) is the *smallest nonreal modulus*, and the local and frequency formulas retain individual zeros in a bounded neighborhood of the endpoint. These references are context, not assumptions of the proof or a claim of priority.
