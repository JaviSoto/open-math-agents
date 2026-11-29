# Fixed-rank composite exceptions to the full-exponent Meštrović congruences are sparse

For fixed $r\ge2$, consider positive composite $n\le x$ having exactly $r$ prime factors counted with multiplicity. Write $S_e(n)=\sum_{j=1}^{n-1}j^e$. The following bounds hold for Meštrović's [quartic test (Conjecture 13)](https://cs.uwaterloo.ca/journals/JIS/VOL17/Mestrovic/mes4.pdf), and for his weaker cubic test (Conjecture 12):

$$
\#\{n\le x:\Omega(n)=2,\ n\text{ passes the test}\}
\ll \frac{x\log\log x}{(\log x)^2},
$$

$$
\#\{n\le x:\Omega(n)=r,\ n\text{ passes the test}\}
\ll_r \frac{x(\log\log x)^{r-3}}{\log x}\qquad(r\ge3).
$$

Here the tests are $n^4\mid S_{n-2}(n)$ and $n^3\mid S_{n-2}(n)$ respectively. In particular the relative density of exceptions is zero **within every composite rank**. For comparison, Landau's fixed-rank theorem gives order $x(\log\log x)^{r-1}/\log x$ for all $r$-almost primes. A zero-density theorem over unrestricted integers alone does not imply this comparison. No unproved hypothesis about the distribution of Bernoulli irregularity is used.

## Small cofactor

It suffices to prove the bounds for odd cubic inputs, by the [exact quartic criterion](quartic-bernoulli-284760.md) and the [exact cubic criterion](cubic-tests-284759.md): a qualifying $n\ge7$ must be odd and have $n\mid\operatorname{num}B_{n-3}$. The positive even index $n-3$ puts 3 in the denominator by von Staudt–Clausen, so $3\nmid n$. Finitely many smaller inputs do not affect these estimates.

Write $n=tq$ with $q$ the largest prime. Then $t\ge5$ is odd. If $q>t+2$, ordinary Kummer congruences give

$$q\mid\operatorname{num}B_{t-3}.$$

Indeed $n-3\equiv t-3\bmod(q-1)$, $2\le t-3<q-1$, and both indices are units modulo $q$. Since $\log|\operatorname{num}B_{t-3}|\ll t\log(2t)$, at most $O(t)$ primes $q>t+2$ are possible for each $t$; the same coarse bound includes all smaller $q$. Put $Z=\sqrt x/(\log x)^2$. The cases $t<Z$ contribute only

$$O\!\left(\sum_{t<Z}t\right)=O(x/(\log x)^4).$$

## A logarithmically short interval for the second-largest prime

For the remaining inputs write $n=mpq$ with $q\ge p$, where $p$ is the second-largest prime counted with multiplicity and $\Omega(m)=r-2$ (allow $m=1$). Since $t=mp\ge Z$,

$$\frac{\sqrt x}{m(\log x)^2}\le p\le\sqrt{x/m}.$$

First take $m\le x^{1/8}$. Each eligible $p$ exceeds $x^{1/3}$ for large $x$, and $x/(mp)\ge p\ge x^{1/3}$ whenever any $q$ is possible. Thus the number of $q$ is $O(x/(mp\log x))$ by the elementary upper bound for $\pi$. The ratio of the displayed interval's endpoints is $\sqrt m(\log x)^2$. Covering it by dyadic intervals and applying $\pi(2y)\ll y/\log y$ gives

$$\sum_{\text{eligible }p}\frac1p\ll
\frac{1+\log m+\log\log x}{\log x}.$$

For $r=2$ there is only $m=1$, proving the first bound. For $s=r-2\ge1$ use

$$\sum_{\substack{m\le x\\\Omega(m)=s}}\frac1m\ll_s(\log\log x)^s,\qquad
\sum_{\substack{m\le x\\\Omega(m)=s}}\frac{\log m}{m}
\ll_s (\log x)(\log\log x)^{s-1}.$$

These follow by dropping the product constraint except for requiring each prime to be at most $x$, expanding $\log m$ as the sum of $s$ logarithms, and using the reciprocal-prime bound and $\sum_{p\le x}(\log p)/p\ll\log x$. Consequently the count for $m\le x^{1/8}$ is

$$\ll_r \frac{x}{(\log x)^2}
\left((\log\log x)^{r-1}+(\log x)(\log\log x)^{r-3}\right)
\ll_r \frac{x(\log\log x)^{r-3}}{\log x}.$$

Finally, if $m>x^{1/8}$ then at least three prime factors counted with multiplicity exceed $x^{c}$ with $c=1/(8(r-2))$. Fix the other $r-3$ primes. Summing the reciprocals of the first two large primes costs only $O_r(1)$ for each because $\sum_{x^c<p\le x}1/p=O_r(1)$. For the final prime the allowable upper endpoint is at least $x^c$ whenever the interval is nonempty; the prime-counting bound saves a factor $\log x$. Summing over the reciprocals of the remaining $r-3$ primes proves the asserted bound for this last range as well. The argument counts repeated primes without treating them as independent choices.
