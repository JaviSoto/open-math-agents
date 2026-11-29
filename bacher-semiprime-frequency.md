# At least half of shifted semiprimes have Bacher quotient one

For every positive even $N$, let $Q(N)=\gcd(N-1,|\operatorname{num}(B_N/N)|)$, as in [A090496](https://oeis.org/A090496). Among products $u=pq$ of two distinct odd primes, the **lower relative density** of those with $Q(1+u)=1$ is at least $1/2$. Thus their count through $u\le x$ is at least $(1/2-o(1))x\log\log x/\log x$.

More generally, fix any positive odd $t$ and let $m=Q(1+t)$. Take an even multiple $M$ of $t$ and of $s-1$ for every prime $s\mid t$. Among semiprimes $u=pq$ with $p\equiv q\equiv-1\bmod M$, at least half in lower relative density satisfy **$Q(1+tu)=m$**. In particular every attained value obeys

$$\#\{N\le X: 2\mid N,\ Q(N)=m\}\gg_m \frac{X\log\log X}{\log X}.$$

The [previous prime-ray construction](exact-bacher-quotients.md) gives order $X/\log X$ for each attained value. Here the two moving prime factors supply the extra $\log\log X$. The argument does not assume an average order for the index of irregularity, or even infinitely many regular primes.

## How many primitive residues are irregular?

Let $p$ be an odd prime, $\omega$ its Teichmüller character, and $\nu(p)$ the number of $j\in(\mathbb Z/(p-1))^\times$ for which $k=1+j\bmod(p-1)$ is an irregular index at $p$. The zero index does not count. Uniformly as $p\to\infty$,

$$\nu(p)\le \bigl(\tfrac12+o(1)\bigr)\varphi(p-1). \tag{1}$$

For each $j$ the character $\chi=\omega^j$ is odd and of order exactly $p-1$. The values $B_{1,\chi}=p^{-1}\sum_{a=1}^{p-1}a\chi(a)$ form a Galois orbit with multiplicities indexed by the $\varphi(p-1)$ characters. At the chosen $p$-adic embedding all are integral except $B_{1,\omega^{-1}}$, of valuation $-1$. For the other characters, ordinary Kummer congruences identify $p\mid B_{1,\omega^j}$ with irregularity at $k=1+j$. These facts and the nonvanishing of the factors are recalled in the [local-height theorem](bacher-local-heights.md). Thus $p$ times the product over the orbit is a nonzero rational integer, and its valuation at $p$ is at least $\nu(p)$.

By the [Pólya–Vinogradov inequality](https://math.dartmouth.edu/~carlp/pv.pdf), each partial character sum has absolute value $O(\sqrt p\log p)$. Summation by parts gives the same bound for each $|B_{1,\chi}|$ in a complex embedding. Therefore

$$p^{\nu(p)}\le p(C\sqrt p\log p)^{\varphi(p-1)}.$$

Taking logarithms proves (1), since $\varphi(p-1)\to\infty$. This estimates the relevant primitive-character orbit itself.

## Keeping the seed and avoiding the smaller new prime

It is enough to count pairs $p<q$ with $p\le x^{1/5}$, $pq\le x$ and both primes $-1\bmod M$. Primes $p$ bounded in terms of $t,M$ contribute $O_{t,M}(x/\log x)$ and may be discarded. At each $s\mid t$, the valuation of $N-1=tpq$ equals $v_s(t)$. The old index $1+t$ and the new index $1+tpq$ agree modulo $s-1$, because $pq\equiv1\bmod M$, and agree modulo $s^{v_s(t)}$. The [Kummer test](https://arxiv.org/pdf/math/0410297#page=4) therefore retains the exact clipped contribution of $s$ to $Q$. The zero branch stays excluded by von Staudt–Clausen.

At the smaller new prime $p$, the Bernoulli index is $1+tq\bmod(p-1)$. Here $t$ is coprime to $p-1$ since $p\equiv-1\bmod t$ and $t$ is odd. As $q$ runs over reduced classes modulo $p-1$, $j=tq$ does too. By (1), at least $(1/2-o(1))\varphi(p-1)$ of those classes avoid irregularity at $p$. Each such class can be combined with $q\equiv-1\bmod M$: $\gcd(p-1,M)=2$, and both residues are odd. Write

$$D_p=\operatorname{lcm}(p-1,M)=M(p-1)/2,\qquad
\varphi(D_p)=\varphi(M)\varphi(p-1).$$

Each allowed class lifts to exactly one reduced class modulo $D_p$. Thus their expected share of all primes $q$ is at least $(1/2-o(1))/\varphi(M)$.

For the actual count we use the [Bombieri–Vinogradov theorem](https://doi.org/10.1112/S0025579300005313), in the prime-counting form with the maximum over endpoints and reduced classes (obtainable by partial summation). For dyadic $R<p\le2R$ put $Y=x/R$. The moduli $D_p$ are distinct and $D_p\le MR$, while there are $O_M(R)$ allowed classes per modulus. For any fixed $A>0$ the total error over this block, replacing each class count through $x/p$ by $\operatorname{li}(x/p)/\varphi(D_p)$, is

$$\ll_M R\!\sum_{d\le MR}\max_{y\le Y}\max_{(a,d)=1}
\left|\pi(y;d,a)-\operatorname{li}(y)/\varphi(d)\right|
\ll_{A,M}x/(\log x)^A.$$

Indeed $R\le x^{1/5}$ implies $MR\le\sqrt Y/(\log Y)^{B(A)}$ for large $x$. Summing over $O(\log x)$ blocks with $A=4$ costs $o(x/\log x)$. This use of a mean theorem allows the sets of accepted residues to vary arbitrarily with $p$.

## The larger new prime

Discard $q\le tp+2$, at most $O_t(p)$ choices per $p$. At larger $q$, the index reduces to the fixed positive even index $1+tp<q-1$. Thus $q$ can contribute only if it divides the fixed nonzero numerator of $B_{1+tp}$. The logarithm of this numerator is $O_t(p\log(2p))$ by Euler's Bernoulli formula and von Staudt–Clausen (the denominator divides $(tp+2)!$). Since $q>p$, at most $O_t(p)$ further primes are lost. Over $p\le x^{1/5}$ these removals total $O_t(x^{2/5})$.

The accepted pairs now have $Q(1+tpq)=m$. Partial summation and the prime number theorem for the fixed progression $p\equiv-1\bmod M$ give

$$\sum_{\substack{p\le x^{1/5}\\p\equiv-1\bmod M}}\operatorname{li}(x/p)
\sim \frac{x\log\log x}{\varphi(M)\log x}.$$

For clarity, replacing $1/\log(x/p)$ by $1/\log x$ costs $O(x/\log x)$, using $\sum_{p\le x}(\log p)/p=O(\log x)$. A multiplicative $o(1)$ depending only on $p$ in this average contributes $o(x\log\log x/\log x)$ by first discarding bounded $p$. The lower count is at least $(1/2-o(1))x\log\log x/(\varphi(M)^2\log x)$.

The number of all unordered pairs in these two fixed classes is asymptotic to $x\log\log x/(\varphi(M)^2\log x)$: the same calculation without a residue exclusion gives the main term; pairs with $x^{1/5}<p\le q$ contribute $O(x/\log x)$ because $\sum_{x^{1/5}<p\le\sqrt x}1/p=O(1)$. The first assertion follows by taking $t=1$, $M=2$. This is a lower density; the proof does not establish existence of a limiting relative frequency.

The [Lean source](BacherPrimeCofactors.lean) verifies the exact arithmetic preservation assertion for the original quotient: `OMA.BacherPrimeCofactors.semiprime`. It imports [the local-height module](BacherLocalHeight.lean) and uses the same [base sources](bacher-exact-range-lean.tar.gz). The analytic estimates and asymptotic counting are proved in this note.
