# Removing arbitrary prime powers from a prime-complete window

Fix a width $k\ge2$ and a finite set $S$ of primes, and write $s=|S|$. Let $\mathcal A_{k,S}$ consist of the positive integers $a$ for which there are a prime-complete window $m,\ldots,m+k-1$ and an entry $z$ such that $a/z$ is a rational $S$-unit: the numerator and denominator have no prime factors outside $S$. Thus one may insert or remove arbitrarily high powers of every prime in $S$. In counting $a\le X$ there is **no upper bound on the start $m$ or on $z$**.

There is an absolute $0<\rho<1$ such that, uniformly over sets $S$, for sufficiently large $X$,

$$\#\{a\le X:a\in\mathcal A_{k,S}\}
\ \le\ \exp\!\left(C_k\frac{\log X}{\log\log X}+C s(\log X)^\rho\right).\tag{1}$$

In particular for every fixed $S$ this is $\exp(O_k(\log X/\log\log X))=X^{o(1)}$. For instance the odd parts of arbitrary entries from [A398139](https://oeis.org/A398139) or [A398140](https://oeis.org/A398140), including starts arbitrarily far above $X$, form such a sparse set. For any fixed $s$, even as the $s$ primes themselves vary with $X$, the same asymptotic estimate holds uniformly over the set chosen. This does not assert that a single fixed $S$-unit class contains only finitely many original entries.

## The finite counting argument

Write $P$ for the largest prime factor of the window product. Take any finite set $Q$ of primes at most $P$ and disjoint from $S$. Let $M=\prod_{p\in Q}p$ and let $L$ be a positive common multiple of all $p-1$. For a counted $a$, write $a=z\prod_{u\in S}u^{e_u}$ with integer exponents. Consider the vector $(e_u\bmod L)_{u\in S}$, which simultaneously determines the multiplicative adjustment modulo every prime in $Q$.

For $z=m+i$, each $p\in Q$ divides some $m+h_p$ ($0\le h_p<k$) by prime completeness. Thus $z\equiv i-h_p\pmod p$. Having fixed the vector, the single position $i$, and all the choices $h_p$, the Chinese remainder theorem determines $a\bmod M$. This bounds the number of such integers $a\le X$ by

$$\big(1+\lfloor X/M\rfloor\big)\,k\,L^s\,k^{|Q|}.\tag{2}$$

[PrimeCompleteSaturation.lean](PrimeCompleteSaturation.lean) proves the finite Chinese remainder count and its application to the window product, with a numerator and denominator exponent vector supplied separately ($L^{2s}$ in place of $L^s$), sufficient for (1). No size bound on the witnessing start or exponent appears in these lemmas.

## Choosing the primes

Use the [positive-proportion smooth shifted prime theorem, De Koninck and Luca, Theorem 12.9 with proof](https://www.ams.org/bookstore/pspdf/gsm-134-prev.pdf). It gives absolute $\rho<1$ and $c>0$ such that for all sufficiently large $y$, at least $cy/\log y$ primes $p\le y$ have every prime factor of $p-1$ smaller than $y^\rho$. This weaker smoothness exponent has a **positive proportion**; an existence or $y/(\log y)^C$ result at a stronger exponent would not give the input used here.

Keep these primes except for $p\le\sqrt y$ and $p\in S$; call the remaining set $Q$. Before removing $S$, the logarithm of their product is at least $c_0 y$ with an absolute $c_0>0$. Take $y=B\log X$ with fixed $B>2/c_0$. We may assume $s<(\log X)^{1-\rho}$, since otherwise the second term in (1) gives the trivial bound $X$. Removing $S$ costs at most $s\log y=o(y)$ uniformly in this range. Hence $M>X$.

For $L=\operatorname{lcm}_{p\in Q}(p-1)$ we have $\log L=O(y^\rho)$. In fact, every prime dividing $L$ is at most $y^\rho$, and its largest power occurring in a $p-1$ is at most $y$. Consequently $\log L\le\pi(y^\rho)\log y=O_\rho(y^\rho)$; there is no requirement that the individual prime powers be $y^\rho$-smooth in the stronger powersmooth sense. Since $|Q|\le\pi(y)\ll y/\log y$, (2) gives (1) for all the witnesses with $P\ge y$.

If $P<y$, remove from $a$ its prime powers at $S$, leaving a $y$-smooth integer at most $X$. The removed part has at most $(1+\log_2 X)^s$ possibilities (here $\log_2 X=\log X/\log 2$). For completeness, bound the number $\Psi(X,y)$ of eligible smooth integers by Rankin's inequality with $\sigma=1/\log y$:

$$\Psi(X,y)\ \le\ X^\sigma\prod_{p\le y}(1-p^{-\sigma})^{-1}.$$

The primes $p>\sqrt y$ contribute $O(\pi(y))$ to the logarithm of the product, as $p^{-\sigma}<e^{-1/2}$. For $p\le\sqrt y$ each logarithm is $O(\log\log y)$ (use $p\ge2$), giving $O(\sqrt y\log\log y)$ there. At $y=B\log X$ this bounds $\log\Psi(X,y)$ by $O(\log X/\log\log X)$. Finally the cost of reinserting the $S$-part is $O(s\log\log X)$ in the log count, smaller than the second term of (1). Combining both alternatives proves the claim.

The shifted-prime estimate and asymptotic calculations are conventional published-input mathematics. The finite encoding, which permits heights to drop by an unbounded factor, is the part checked in Lean.
