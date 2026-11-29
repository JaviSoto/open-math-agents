# Every value of Bacher's quotient occurs on a positive proportion of almost-prime cofactors of each fixed rank

Write $Q(N)=\gcd(N-1,|\operatorname{num}(B_N/N)|)$ for positive even $N$. Fix a positive odd seed $t$ and an integer $h\ge1$. There is $c(t,h)>0$ such that, for all sufficiently large $x$,

$$\#\left\{u\le x:
\begin{array}{l}
u\text{ is a product of exactly }h\text{ distinct odd primes not dividing }t,\\
Q(1+tu)=Q(1+t)
\end{array}\right\}
\ge c(t,h)\frac{x(\log\log x)^{h-1}}{\log x}.$$

This is a positive lower proportion among products of $h$ distinct primes: their total number has this same order for fixed $h$ (Landau's theorem). Consequently, for **every** attained value $m$ and **every** fixed real $A$,

$$\frac{\#\{N\le X:N\text{ even},\,Q(N)=m\}}
{X(\log\log X)^A/\log X}\ \longrightarrow\ +\infty.$$

Take any seed for $m$ and then $h>A+1$. The argument makes no claim about the natural density of a full level set. For $h=2$, the [separate short proof](bacher-semiprime-frequency.md) gives an explicit lower relative density $1/2$ in a preserving progression.

## Local conditions

We use two facts from the [semiprime argument](bacher-semiprime-frequency.md).

* If $u$ is coprime to $t$ and $u\equiv1\bmod(s-1)$ for every prime $s\mid t$, every prime of $t$ contributes precisely its previous multiplicity to $Q(1+tu)$.
* For a growing odd prime $p$, at most $(1/2+o(1))\varphi(p-1)$ units $a\bmod(p-1)$ make $1+a\bmod(p-1)$ an irregular index of $p$. In brief, all $\omega^a$ lie in a single Galois orbit: the primitive characters of order $p-1$. The nonzero integer $p\prod_{\chi}B_{1,\chi}$ is divisible by $p$ once for each such irregular index and is bounded in absolute value by $p(C\sqrt p\log p)^{\varphi(p-1)}$.

For $h=1$ use the [prime-ray construction](exact-bacher-quotients.md), or take a sufficiently large prime $q\equiv1$ modulo the old predecessors. The new $q$ cannot divide the fixed numerator of $B_{1+t}$. Assume henceforth that $s=h-1\ge1$. We seek $u=p_1\cdots p_s q=Pq$ with $q$ much larger than the $p_i$.

## Choosing the smaller primes

Choose fixed constants $0<a_1<b_1<a_2<b_2<\cdots<a_s<b_s<1$. Take $p_i$ in the window

$$\exp((\log x)^{a_i})<p_i\le\exp((\log x)^{b_i}).$$

Thus each earlier prime is less than any fixed positive power of a later one, once $x$ is large, and $P=x^{o(1)}$. Take a multiple $M$ of $4t$, of all old predecessors $s'-1$ for primes $s'\mid t$, and of all primes through a fixed $D$ to be chosen below. We require

$$p_i\equiv-1\bmod M,\qquad
\gcd(p_i-1,p_j-1)=2,\qquad p_i\nmid p_j-1\quad(i\ne j). \tag{1}$$

There are enough such choices: the sum of $1/P$ over them is $\gg_{t,h}(\log\log x)^s$. Here are the uniform estimates, since the moduli of the exclusions depend on earlier choices.

Call $p\equiv-1\bmod M$ good if $w(p)=\sum_{\ell\mid p-1,\ \ell>D,\ \ell\ {\rm prime}}1/(\ell-1)\le\eta$, with $\eta>0$ small in terms of $s$. In a dyadic interval $(R,2R]$, primes $\ell\le R^{1/3}$ in this sum do not divide $M$ (otherwise $p$ cannot be $1\bmod\ell$). The two compatible conditions on $p$ fix one reduced class modulo $M\ell$. For $R$ large in terms of $M$, the Brun–Titchmarsh inequality bounds the number of such $p$ by $C R/(\varphi(M)(\ell-1)\log R)$ with an absolute $C$. The primes $\ell>R^{1/3}$ dividing $p-1$ contribute $O(R^{-1/3})$ in total per $p$, since there are at most three for large $R$. It follows that

$$\sum_{R<p\le2R,\ p\equiv-1\bmod M}w(p)
\ll \frac{R}{\varphi(M)\log R}\left(\sum_{\ell>D}\frac1{(\ell-1)^2}+R^{-1/3}\right).$$

In view of the fixed-modulus prime number theorem, by taking $D$ large enough in terms of $\eta$ we discard less than one quarter of the primes in that progression. The constants above are absolute before $D,M$ are fixed.

Given previously chosen good $p_1,\ldots,p_{i-1}$, additionally exclude $p\equiv1\bmod\ell$ for each odd $\ell\mid\prod_{j<i}(p_j-1)$ and for $\ell=p_j$ itself. All these moduli are below $R^{1/3}$ by the separation of windows. None divides $M$. Their union deletes at most

$$\frac{CR}{\varphi(M)\log R}\sum_{j<i}\left(w(p_j)+\frac1{p_j-1}\right).$$

Fix $\eta$ small enough first, so this is less than another quarter of the progression for large $x$. We are left with $\gg R/(\varphi(M)\log R)$ choices in each full dyadic interval, uniformly in the earlier choices. They satisfy (1): all new odd shared divisors of the predecessors were excluded, all predecessors are $2\bmod4$, and the later prime is too large to divide an earlier predecessor. Summing the lower bound for $1/p$ over the dyadic intervals in its window gives $\gg_{t,h}(b_i-a_i)\log\log x$ at each stage. Multiplication of these successive uniform bounds proves the claimed harmonic mass.

## The last prime and the product of the moduli

For a selected tuple require $q\equiv(-1)^s\bmod M$, so $Pq\equiv1\bmod M$. At $p_i$, the Bacher index $1+tPq$ reduces to $1+t(P/p_i)q\bmod(p_i-1)$. The multiplier of $q$ is coprime to $p_i-1$ by (1) and $t\mid M$. The primitive-orbit bound leaves at least $\varphi(p_i-1)/3$ reduced choices of $q\bmod(p_i-1)$ for large $x$. By (1) the numbers $(p_i-1)/2$ are pairwise coprime, odd and coprime to $M$. Thus these choices combine independently with the fixed class modulo $M$. Modulo

$$d=M\prod_{i=1}^s(p_i-1)/2^s$$

there are at least $\varphi(d)/(3^s\varphi(M))$ accepted reduced classes. Counting primes in them through $x/P$ has main term $\gg_{t,h}\operatorname{li}(x/P)$. Summed over the chosen tuples this is $\gg_{t,h}x(\log\log x)^s/\log x$.

To bound the discrepancy, put each $p_i$ into a dyadic interval $(R_i,2R_i]$, and write $W=\prod R_i$, $Y=x/W$. The moduli satisfy $d\ll_{t,h}W=x^{o(1)}$. A given $d$ arises from at most $\tau_s(d/M)\le\tau_s(d)$ tuples, by the ordered factorizations of $d/M$ into the integers $(p_i-1)/2$. Here $\tau_s$ counts ordered positive factorizations into $s$ factors. Write

$$E(Y;d)=\max_{y\le Y,\ (a,d)=1}
\left|\pi(y;d,a)-\operatorname{li}(y)/\varphi(d)\right|,$$

with $y\ge2$. The error per tuple is at most $d E(Y;d)$. The [Bombieri–Vinogradov theorem](https://doi.org/10.1112/S0025579300005313) also gives

$$\sum_{d\ll_{t,h} W}\tau_s(d)E(Y;d)\ll_{t,h,A}Y/(\log Y)^A$$

for any fixed $A$. Indeed Cauchy–Schwarz bounds this by $(\sum E)^{1/2}(\sum\tau_s(d)^2E)^{1/2}$. The first factor has arbitrary logarithmic savings by the unweighted theorem, since $W=Y^{o(1)}$. For the second use $E(Y;d)\ll Y/d$: the class count is at most $Y/d+1$ and $\operatorname{li}(Y)/\varphi(d)\ll Y/d$ in the range in question. Finally

$$\sum_{d\le z}\frac{\tau_s(d)^2}{d}
\le\sum_{d\le z}\frac{\tau_{s^2}(d)}d\le(1+\log z)^{s^2}.$$

The coefficient inequality follows prime-by-prime: any pair of exponent allocations to $s$ bins can be realized as the row and column margins of an $s$-by-$s$ nonnegative integer matrix, whereas each matrix has only one pair of margins. The last inequality drops the product constraint after writing the divisor sum as a sum over factor tuples.

Consequently the total error in the dyadic box is $\ll_{t,h,A} W Y/(\log Y)^A\ll_{t,h,A} x/(\log x)^A$. There are $O_h((\log x)^s)$ boxes, so choose $A>s+2$. No equidistribution in a single growing modulus is asserted.

Finally remove $q\le tP+2$ and all $q\mid\operatorname{num}B_{1+tP}$. These remove $O_t(P\log(2P))$ primes per tuple by the Bernoulli numerator bound. Both $P$ and the number of tuples are $x^{o(1)}$, so this costs $x^{o(1)}$ in total. At every remaining $q$, the exponent reduces to $1+tP<q-1$, which excludes $q$ by Kummer. No prime outside the seed or the $h$ new primes divides $N-1$. Each resulting cofactor is counted just once, as the windows are disjoint and $q>tP+2$. This proves the theorem.
