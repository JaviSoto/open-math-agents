# Spacing and curvature of individual nonreal Bernoulli zeros

Put $s=2\pi e$, $d=s+2\pi i$, $u_n=(n+\tfrac12\log n)/s$ and $A=s/(\sqrt{2\pi}(e^s-1))$. Consider the right-hand upper branch, $\Re z\ge1/2$, $\Im z>0$. Reflection and conjugation give the others.

For any sequence of roots with $y=\Im z\to\infty$ and $y=o(n)$, the next root in order of increasing height is separated by

$$z_{\rm next}-z=\frac{2\pi i}{d}+o(1)=\frac{1+ie}{1+e^2}+o(1). \tag{1}$$

The tangent lattice itself is explicit. Define

$$z^0_{n,k}=\frac{s u_n-\log A+i\pi n/2+2\pi i k}{d},\qquad k\in\mathbb Z.$$

For any sequence of indices with $y^0=\Im z^0_{n,k}\to\infty$ and $y^0=O(\sqrt n)$ there is a unique root at distance $o(1)$ from

$$z^0_{n,k}+\frac{s^2(z^0_{n,k}-u_n)^2}{2nd}. \tag{2}$$

Conversely every root with $y\to\infty$, $y=O(\sqrt n)$ has this form up to $o(1)$. Consequently the uncorrected lattice has $o(1)$ error while $y=o(\sqrt n)$. At $y^0/\sqrt n\to b>0$ its indexed displacement tends to the explicit nonzero complex constant

$$\frac{s^2}{2d}(e^{-1}+i)^2 b^2.$$

The global zero attractor and its density are classical topics in [Delange (1987)](https://zbmath.org/3981250), [Mangual](https://arxiv.org/abs/math/0703452), and the general Appell theory of [Boyer–Goh](https://arxiv.org/abs/0809.1266). Here the conclusions are on the unscaled distance between individual roots down to heights growing arbitrarily slowly. The following derivation uses horizontal Bernoulli differences instead of a global asymptotic formula.

## A phase on the actual complex coordinate

Write $m=\lfloor\Re z\rfloor$, $T_n(z)=(2\pi)^n B_n(z)/n!$, and $\lambda=(n-1)/z$. In the region $cn\le\Re z\le Cn$, $|\Im z|=o(n)$, with any fixed $0<c<C$, one has uniformly

$$\sum_{\ell=1}^{m}(1-\ell/z)^{n-1}
=\frac1{e^\lambda-1}+O(1/n). \tag{3}$$

In fact $\Re\lambda$ is bounded below by a positive constant. Up to $\ell=n^{1/3}$, expand the logarithm to see that the term differs from $e^{-\lambda\ell}$ by $O(e^{-c_1\ell}\ell^2/n)$. For the remainder, writing $x=\Re z$ gives
$|1-\ell/z|^2=1-\ell(2x-\ell)/|z|^2\le1-c_2\ell/n$ for $\ell\le m$. Both tails are exponentially small in $n^{1/3}$. In this region $e^\lambda-1$ stays bounded and bounded away from zero.

The translation identity gives the exact decomposition $T_n(z)=T_n(z-m)+(2\pi)^n z^{n-1}\sum_{\ell=1}^{m}(1-\ell/z)^{n-1}/(n-1)!$. For $1\ll y=o(n)$, enlarging the Bernoulli coefficient contour to radius $3\pi$ at $z-m$ shows

$$T_n(z-m)=-i^n e^{-2\pi i z}(1+O(e^{-4\pi y}+e^{-c_3 n})).$$

Indeed the sole other residue has relative magnitude $e^{-4\pi y}$; the integral divided by $e^{2\pi y}$ costs $O((2/3)^n e^{3\pi|z-m|-2\pi y})$. Thus, put

$$G_n(z)= (n-1)\log z+n\log(2\pi)-\log((n-1)!)
          -\log(e^{(n-1)/z}-1)+2\pi i z-i\pi n/2. \tag{4}$$

Take the real logarithms on the positive axis and continue them in the region above; concretely, $\log(e^\lambda-1)=\lambda+\log(1-e^{-\lambda})$ with the last log principal, since $\Re\lambda>0$. The normalized polynomial $i^{-n}e^{2\pi i z}T_n(z)$ is

$$e^{G_n(z)}(1+O(1/n))-1+O(e^{-4\pi y}+e^{-c_3n}). \tag{5}$$

The error estimates hold pointwise on every disk of fixed radius remaining in the region. The floor in (3) is used only for the estimate; the normalized polynomial and $e^{G_n}$ are holomorphic on these disks.

## Accounting for consecutive zeros

The [lower bound on nonreal modulus](bernoulli-nonreal-transition.md) and the elementary global bound $|z|<n$ put all the roots in question in the above region: $x\ge cn$ since $|z|\ge u_n-O(1)$ and $y=o(n)$. At a root (5) implies $\Re G_n=O(n^{-1}+e^{-4\pi y})$ and $G_n(z)=2\pi i k+O(n^{-1}+e^{-4\pi y})$ for some integer $k$. Stirling gives $|z|/n\to1/s$, by taking real parts in (4) and dividing by $n$. Hence $z/n\to1/s$, and throughout a fixed-radius neighborhood $G_n'\to d$ uniformly.

In coordinates $z+w$ centered at this root, (5) now converges, locally uniformly in $w$, to $e^{dw}-1$ (after the normalization in (5)). Its zeros are simple and spaced by $2\pi i/d$, with positive imaginary spacing. Rouché gives one actual zero near the next limiting zero. To ensure none at an intermediate height escape these bounded neighborhoods horizontally, consider another root $z'$ with $\Im z'-\Im z=O(1)$. Both real parts divided by $n$ tend to $1/s$. Since $G_n'\to d$ uniformly on the straight segment joining them,

$$s(\Re z'-\Re z)-2\pi(\Im z'-\Im z)+o(|z'-z|)=o(1)$$

for the real-part difference. This forces $\Re z'-\Re z=O(1)$. The local zero count on a compact rectangle therefore exhausts all intervening candidates. This proves (1), including eventual simplicity of these zeros.

## The quadratic displacement

For $|w|=O(\sqrt n)$, expand (4) at $z=u_n+w$:

$$G_n(u_n+w)=d\,w+2\pi i u_n-i\pi n/2+\log A
                 -\frac{s^2 w^2}{2n}+o(1). \tag{6}$$

The remainder is uniform on each such disk with fixed implied constant. In the logarithm of $z$ write $z=(n/s)(1+(\tfrac12\log n+s w)/n)$. The cubic remainder after multiplication by $n-1$ is $O((\log n+|w|)^3/n^2)=o(1)$; the mixed quadratic term costs $O(|w|\log n/n)=o(1)$. Stirling contributes $\log(s/\sqrt{2\pi})$, and $(n-1)/z=s+o(1)$ contributes $-\log(e^s-1)$.

For $y^0=O(\sqrt n)$, taking real parts of the defining equation for $z^0$ gives $\Re z^0-u_n=(2\pi y^0-\log A)/s=O(1+y^0)$. Substitute the corrected center in (2) into (6): its value is $2\pi i k+o(1)$, and its fixed-radius translates have increments tending to $d w$. Equation (5) and Rouché provide precisely one root at distance $o(1)$.

Conversely, a root of height $y=O(\sqrt n)$ satisfies $\log((2\pi)^n|z|^{n-1}/(n-1)!)=2\pi y+O(1)$ by (5); at $|z|=u_n$ this real logarithm is $O(1)$. Its radial derivative on the intervening segment stays bounded below, since $|z|/n\to1/s$. Thus $||z|-u_n|=O(1+y)$ and $|\Re z-|z||=O(y^2/n)$, placing $w=z-u_n$ in (6). On subtracting the linear equation for the same index $k$, one first obtains $z-z^0=O(1)$ and then (2) to $o(1)$. The stated limit at scale $\sqrt n$ follows by dividing $z^0-u_n$ by $\sqrt n$.

## A numerical check with certified individual roots

Run [the comparison script](bernoulli_root_spacing.py) with python-flint:

    python bernoulli_root_spacing.py 256 512 1024 2048

It chooses the lattice index nearest to height $\sqrt n/5$ and certifies a radius-$2^{-n}$ disk containing an actual root via Taylor's theorem and interval evaluation. In detail, for its center $c$ and radius $r$ it tests $2|T_n(c)|<r|T_n'(c)|$ and $2r\sup|T_n''|<|T_n'(c)|$. Here $\sup|T_n''|\le16\pi^2\exp(2\pi(|c|+r))$ follows by applying the Bernoulli coefficient bound to $B_{n-2}$. The contraction $z\mapsto z-T_n(z)/T_n'(c)$ has exactly one fixed point in the disk. Rounded distances from these enclosed roots are:

| $n$ | index $k$ | height | linear error | quadratic error |
| ---: | ---: | ---: | ---: | ---: |
| 256 | −38 | 3.600841 | 0.419225 | 0.178678 |
| 512 | −83 | 4.872942 | 0.396235 | 0.119247 |
| 1024 | −175 | 6.816023 | 0.395402 | 0.081827 |
| 2048 | −363 | 9.403367 | 0.381838 | 0.055260 |

At this square-root height the asymptotic linear error is $0.36397069\ldots$; only the curvature-corrected error tends to zero.
