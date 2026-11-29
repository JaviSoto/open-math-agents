# A drop in height is a loss of three real Bernoulli roots

Let $R_n$ be the number of real roots of $B_n$, with multiplicity, and $y_n$ its least positive root height (the least positive imaginary part). Use the increasing function $h$, $s=2\pi e$, $u_n=(n+\tfrac12\log n)/s$ and $A=s/(\sqrt{2\pi}(e^s-1))$ of [the height formula](bernoulli-root-resets.md). Then

$$h(y_n)=\frac{R_n}{4}-u_n+1+\frac{\log A}{s}+o(1). \tag{1}$$

This holds for all $n\to\infty$, including degrees near a limiting multiple real root, where the formula using just the fractional part has a discontinuity. For all sufficiently large $n$,

$$y_n<y_{n-1}\ \Longleftrightarrow\ R_n=R_{n-1}-3,\qquad
y_n>y_{n-1}\ \Longleftrightarrow\ R_n=R_{n-1}+1.$$

The real-root count is [OEIS A094937](https://oeis.org/A094937). For detailed earlier work on predicting that count from the degree alone, see [Edwards and Leeming](https://doi.org/10.1016/j.jat.2012.02.004). The input on the right of (1) is the *actual* count. The statement here concerns its relationship with the nearest nonreal roots.

## Counting the occupied intervals

Write $\Phi_n=n/4-u_n+\log(A)/s-h(0)$ and $Q_n$ for the nearest integer to $\Phi_n-(h(y_n)-h(0))$. The companion proof showed that the distance to this integer tends to zero. We shall identify it, for all large $n$, as

$$Q_n=\frac{n-R_n}{4}-1. \tag{2}$$

Consider full unit intervals on the right of $1/2$, centered at $c=n/4+L$ for $L\in\mathbb Z$. These are successive lobes, each containing precisely the two real comparison zeros $c\pm1/4$ of $\cos(2\pi x-n\pi/2)$. The endpoints have cosine $-1$. In the central region $\tfrac12\le x\le u_n-C$, with $C$ a sufficiently large fixed constant, each *full* lobe contains exactly two real roots: the small disjoint disks proved in the [transition estimate](bernoulli-nonreal-transition.md) contain one each and there are no others. On the initial partial lobe cut at $1/2$, the count also agrees with the comparison count: for even $n$ the center line is a quarter-unit from the nearest comparison roots, and for odd $n$ its comparison zero is exactly the polynomial root $1/2$ by reflection. Take $C$ with a fixed margin to cover the disks at either end. Above $u_n+C$ there are no real roots for sufficiently large $C$ by the fixed-height upper localization proof (its prefactor argument applies to real roots as well).

It remains to inspect a bounded number of intervening lobes. Pass in any sequence of degrees to a subsequence for which $n\bmod4=j$, $t_n=\{u_n\}\to t$, and then, when considering a single transition lobe, $c-\lfloor u_n\rfloor=d$ is fixed. Its [limiting equation](bernoulli-nonreal-transition.md) at $x=c+w$, $-1/2\le w\le1/2$, is

$$A e^{-st}e^{sd}= 2 e^{-sw}\cos(2\pi w).$$

The right side is positive only for $|w|<1/4$. There it has a unique nondegenerate maximum, $e^{s h(0)}$, at $w_*=-\arctan(e)/(2\pi)$. It has two simple roots of the stated level below this maximum, no roots above it, and a double root at equality. The polynomial root counts in the first two cases agree for sufficiently large members of the subsequence: uniform convergence excludes the rest of the compact real interval, and Rouché on conjugate-symmetric disks about simple real zeros makes the corresponding roots real. At equality, exactly two roots converge to $w_*$; they are either real, counted with multiplicity, or a conjugate nonreal pair. There are no other real roots in this interval.

The comparisons below or above the maximum correspond respectively to $\lim(\Phi_n+L)<0$ or $>0$. These levels differ by one in consecutive lobes. Hence along each such subsequence the occupied full lobes have two real roots apiece and form an initial segment; there is at most one ambiguous lobe, at the end. Endpoint zeros do not intervene, since both sides of the displayed equation have opposite signs at $w=\pm1/2$. Let $L_n$ be the index of the first empty full lobe on the right.

If the phases stay away from an integer, $L_n=-\lfloor\Phi_n\rfloor=-Q_n$. If $\Phi_n-E_n\to0$ for integers $E_n$, the ambiguous lobe has index $-E_n$. When its pair is nonreal, $y_n\to0$, so $Q_n=E_n$ and $L_n=-E_n$. When its pair is real, $h(y_n)-h(0)\to1$: by the fixed-width localization, the only way for nonreal roots to approach the real axis in this subsequence would be to approach the sole double model zero, and the disk there already contains its two real roots. The next height of the model is $h^{-1}(h(0)+1)$. Thus $Q_n=E_n-1$ and $L_n=1-E_n$. These arguments, passing if necessary to a further subsequence with fixed pair type, prove $L_n=-Q_n$ eventually in all degrees.

The number of roots strictly to the right of $1/2$ is therefore exactly the count of comparison zeros in

$$\frac12<x<\frac n4+L_n-\frac12.$$

Indeed each occupied full lobe contributes two, the initial partial lobe has its central comparison count, and all subsequent full lobes are empty. Write the comparison zeros as $x=n/4+1/4+k/2$. The permitted integers satisfy

$$\left\lfloor(1-n)/2\right\rfloor+1\le k\le2L_n-2.$$

Reflection doubles this count, with the central root added for odd $n$. This gives $R_n=n+4L_n-4$, proving (2). Substituting (2) into $\Phi_n-Q_n=h(y_n)-h(0)+o(1)$ gives (1). Lastly $y_n<y_{n-1}$ exactly when $Q_n-Q_{n-1}=1$ eventually, by the height formula. The only other possibility is a rise and zero integer increment, proving both equivalences.
