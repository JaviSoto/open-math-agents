# A quantitative sieve for Bernoulli divisibility at a linear operand

Fix positive integers $A,B$. Write $N_{2u}=|\operatorname{num}B_{2u}|$ and let $E_{A,B}(x)$ count $1\le u\le x$ such that every prime factor of $Au+B$ divides $N_{2u}$. There is an effective absolute $c>0$ such that, for all sufficiently large $x$ depending effectively on $A,B$,

$$ E_{A,B}(x)\ \ll\ x\exp\!\left(-c\frac{\log\log x}{\log\log\log x}\right). $$

Thus the bound applies to all four divisibility tests in [Meštrović’s Conjectures 12, 13, 15, 16](density-zero-mestrovic.md). The implied constant can also be absolute. No numerical starting value for the estimate is claimed.

For $p>2$, put $h_p=(p-1)/2$ and $I_p=\{1\le j<h_p:p\mid N_{2j}\}$. As in the [qualitative proof](density-zero-mestrovic.md), for $p\nmid 2AB$ the event

$$ D_p=\{p\mid Au+B,\quad u\bmod h_p\notin I_p\} $$

excludes $u$. For large enough $p$, its density $a_p=(1-|I_p|/h_p)/p$ on the period $m_p=p h_p$ lies between $1/(3p)$ and $1/p$. The size threshold follows effectively from the explicit class-number inequalities in [Seki, Proposition 5, proof](https://math.colgate.edu/~integers/y22/y22.pdf#page=11). In what follows, take $x$ integral; replacing a real $x$ by its floor makes no difference.

### 1. A supply of primes with few shared factors in their periods

Set

$$ T=\log\log x,\qquad y=x^{1/(100T)},\qquad W=\exp(\sqrt{\log y}),\qquad z=T^3. $$

Let $P$ consist of $W<p\le y$ with $p\equiv3\pmod4$ for which $h_p$ has no prime divisor $\le z$. Eventually $W$ exceeds $2AB$ and the class-number threshold. We first show that

$$ H_0=\sum_{p\in P}1/p\gg T/\log T. \tag{1} $$

For $3\le\ell\le z$ prime write $b_\ell=1/(\ell-1)$. Exclude $p\equiv1\pmod\ell$ by lower Bonferroni through the first odd $J\ge10\log T$; the restriction modulo $4$ already makes $h_p$ odd. Each subset of $j\le J$ excluded primes has squarefree product $d\le z^J$. CRT selects a single reduced class $a\pmod{4d}$. Uniformly for these $d$, partial summation gives

$$ \sum_{W<p\le y,\ p\equiv a\ (4d)}\frac1p
 =\frac{\log\log y-\log\log W}{2\varphi(d)}+
 O\!\left(\frac1{\log W}\right). $$

Here is an effective justification of the uniformity. [Bennett, Martin, O’Bryant and Rechnitzer, Theorem 1.3](https://arxiv.org/pdf/1802.00085) bound $|\pi(v;q,a)-\operatorname{Li}(v)/\varphi(q)|\ll v/\log^2 v$ above an explicit threshold, at most $8\cdot10^9$ for $q\le10^5$ and $\exp(0.03\sqrt q\log^3 q)$ otherwise. Here $q\le4z^J=\exp(O((\log T)^2))$, whereas $\log W=\sqrt{\log y}=\exp((1/2+o(1))T)$. The threshold is therefore below $W$. There are at most $z^J$ different $d$, so the total error is $o(1)$.

In the main term $1/\varphi(d)=\prod_{\ell\mid d} b_\ell$. By the Mertens estimates for primes,

$$ \prod_{3\le\ell\le z}(1-b_\ell)\asymp 1/\log z,\qquad
 S:=\sum_{3\le\ell\le z}b_\ell=\log\log z+O(1), $$

where products and sums here range over primes. For the product, replacing $1-1/\ell$ by $1-1/(\ell-1)$ changes it by a factor bounded between absolute positive constants, since the ratios differ from $1$ by $O(1/\ell^2)$. The truncation error is at most $\sum_{j>J}S^j/j!=o(1/\log z)$ by $j!\ge(j/e)^j$. Finally $\log\log y-\log\log W=\tfrac12\log\log y\sim T/2$, proving (1). Also $H_0\le 2T$ for large $x$.

### 2. Intersections on the common period

Join distinct $p,q\in P$ when $\gcd(m_p,m_q)>1$, and let $V$ be the sum of $1/(pq)$ over the **unordered** joined pairs. We claim $V\ll1/T$. If $p<q$ and $p\mid h_q$, forgetting primality of $q$ bounds their contribution by

$$ \sum_{p>W}\frac1p\sum_{1\le k\le y/p}\frac1{kp+1}
 \ll \frac{1+\log y}{W}. $$

The reverse $q\mid h_p$ is impossible. In every other joined pair, some prime $\ell>z$ divides both $h_p$ and $h_q$. Put $S_\ell=\sum_{W<p\le y,\ p\equiv1\ (\ell)}1/p$, now allowing all primes in that progression. For $\ell\le\sqrt W$, the [Montgomery–Vaughan Brun–Titchmarsh inequality, Theorem 2](https://personal.science.psu.edu/rcv4/personal/Publications/large_sieve.pdf#page=3), applied for $v\ge W$ with $\log(v/\ell)\ge\tfrac12\log v$, and partial summation give $S_\ell\ll T/\ell$. For $\ell>\sqrt W$ the elementary integral bound over $p=k\ell+1$ gives $S_\ell\le(1+\log y)/\ell$. Consequently

$$ V\ll \frac{1+\log y}{W}+\frac{T^2}{z}+\frac{(1+\log y)^2}{\sqrt W}\ll 1/T. \tag{2} $$

Discard any $p$ whose neighbors have total reciprocal weight greater than $1$. The discarded reciprocal weight is at most $2V$, by summing over directed edges. Let $P'$ be the retained set and $H=\sum_{p\in P'}1/p$. Equations (1) and (2) give $T/\log T\ll H\le2T$.

Work first on the uniform residue space modulo $\operatorname{lcm}_{p\in P'}m_p$. The graph restricted to $P'$ is a dependency graph for the events $D_p$: any two disjoint collections with no edges between them have coprime products of periods, so their full families of indicator variables are independent by CRT. For $p\ne q$ we have $\Pr(D_p\cap D_q)\le1/(pq)$ since the distinct raw prime divisibilities are independent. The parameters for [Janson’s version of Suen’s inequality](https://doi.org/10.1002/%28SICI%291098-2418%28199810%2F12%2913%3A3%2F4%3C467%3A%3AAID-RSA15%3E3.0.CO%3B2-W) therefore satisfy

$$ \mu=\sum a_p\ge H/3,\qquad
 \delta=\max_p\sum_{q\sim p}a_q\le1,\qquad
 \Delta=\sum_{\{p,q\}\text{ edge}}\Pr(D_p\cap D_q)\le V. $$

The inequality, which requires no monotonicity of the events, yields

$$\Pr_{\mathrm{per}}(\text{no }D_p)\le\exp(-\mu+\Delta e^{2\delta})
 \ll e^{-H/3}. \tag{3}$$

### 3. Transfer to the interval $[1,x]$

The complete common period can be larger than $x$. Use upper Bonferroni through the first even $s\ge6H$, comparing only the intersections that occur in this finite truncation. Every $j$-tuple of distinct primes has joint period at most $y^{2j}$; its probability under uniform sampling from $[1,x]$ differs from its periodic probability by at most $y^{2j}/x$, by counting full periods and the remainder. There are at most $y^j$ tuples, so the error over $1\le j\le s$ is at most $s y^{3s}/x=O(x^{-1/2})$, since $s\le 12T+2$.

On the common period, lower Bonferroni through $s+1$ shows that the even truncation exceeds the actual avoidance probability by at most the sum of all $(s+1)$-fold intersection probabilities. Each such probability is at most $1/\prod p$, by simultaneous divisibility of $Au+B$ by the distinct primes. Their total is at most $H^{s+1}/(s+1)!\le(e/6)^{s+1}$. Combining this with (3) proves the claimed bound.

The estimate has a specified asymptotic rate and effective constants, using the explicit progression bound above. It is a paper proof; the cited arithmetic reductions, not the quantitative sieve, are what the accompanying Lean files check.

### How many prime factors fail the test?

Except for $O(x\exp(-cT/\log T))$ integers $u\le x$, at least $cT/\log T$ distinct primes divide $Au+B$ but do not divide $N_{2u}$. To see this, give each prime in $P'$ a separate independent fair coin and count $D_p$ only when its coin shows heads. The dependency graph is unchanged. The mean is halved, while $\delta$ and $\Delta$ do not increase. The same finite-interval Bonferroni comparison applies, since a $j$-fold intersection is simply multiplied by $2^{-j}$. If $X(u)$ counts the original violations in $P'$, the probability of no marked violation equals $\mathbb E_{u\le x}[2^{-X(u)}]\ll e^{-H/6}$. Markov’s inequality gives $\Pr(X(u)\le H/8)\ll 2^{H/8}e^{-H/6}$. Each witness prime is larger than $W$, so on the same nonexceptional set the product of the distinct missing primes has logarithm at least $c\sqrt{\log x\,\log\log x}/\log\log\log x$.
