# Prime-factor ranks on progressions of exact Bacher values

The three-term word $37,1,37$ for $Q(N)=\gcd(N-1,|\operatorname{num}(B_N/N)|)$ has an exact prime-counting law. Write $\Omega(d)$ for the number of prime factors of $d$ with multiplicity. Among positive-step progressions of even $N_0,N_1,N_2$, the smallest possible rank vector $(\Omega(N_i-1))_{i=0}^2$ for this word at sufficiently large starts is $(2,2,2)$. Its middle coordinate cannot be 1, although the value $1$ itself occurs on every sufficiently large prime increment $N-1$.

There are **exactly 12,772,391** progressions attaining this vector with $N_2\le10^8$. Their count up to $X$ is asymptotic to

$$\frac{\mathfrak C_2}{197136}\,\frac{X^2}{(\log X)^3},
\qquad \mathfrak C_2=\prod_{p>2}\bigl(1-(p-1)^{-2}\bigr).$$

The constant is the familiar twin-prime product, arising here from three primes in arithmetic progression. Its appearance does not assume the twin-prime conjecture. More generally, there is a finite decision procedure for the least simultaneous ranks of **any** exact Bacher word and an asymptotic formula for each minimal rank vector.

## The rank test

Let $k\ge2$ and let $\boldsymbol m=(m_0,\ldots,m_{k-1})$ be a realizable word of positive integers. As in the [finite-word theorem](bacher-progression-words.md), write

$$C_L(d)=\gcd(d,L,|\operatorname{num}B_{1+d}|).$$

Fix a positive even multiple $L$ of every $m_j$ and of every prime up to $k$, with $p-1\mid L$ and $p m_j\mid L$ for every $p\mid L$ prime and every $j$. Put $T=L^{k+2}$. Enumerate pairs of residues $0\le a,b<T$, $a$ odd and $b$ even. Keep the pair if, for $d_j=a+jb$:

1. $C_L(d_j)=m_j$ for each $j$;
2. $v_p(d_j)<v_p(T)$ for every $p\mid L$ and every $j$.

For each kept pair set $t_j=\gcd(d_j,T)$ and record the rank vector $(1+\Omega(t_j))_j$. The minimal elements of the resulting finite list under coordinatewise comparison are **exactly** the minimal vectors recurring at unbounded starting indices. In particular they decide whether arbitrarily large-start realizations exist below any specified collection of rank ceilings. The least possible total rank at unbounded starts is the minimum of $\sum_j(1+\Omega(t_j))$ over the kept pairs.

### A common change of start

Take any actual progression, write its positive increments $D_j=x+jy$, and assume $x>T$. For each $p\mid L$, let $\beta=v_p(L)$. Among the $k+1$ consecutive integers $\beta,\ldots,\beta+k$, choose $A_p$ unequal to each of the $k$ valuations $v_p(D_j)$. Put $z=\prod_{p\mid L}p^{A_p}$. This positive multiple of $L$ shifts every increment by the same amount, so it preserves all passing tests. Unequal valuations give the exact formula

$$v_p(D_j+z)=\min(v_p(D_j),A_p)<(k+2)\beta=v_p(T).$$

In particular, the new clipped cofactor divides the old one for every coordinate. Reduce the shifted start and unchanged step modulo $T$: the resulting pair passes both tests above. Since $D_j>T$, the factor $D_j/\gcd(D_j,T)$ is larger than 1. Thus the recorded rank vector is coordinatewise at most the actual vector. Moreover, if before the shift any $p$ reached $v_p(T)$ in some row, then the inequality in **that row** is strict.

### Attaining and counting the minimal vectors

For any kept pair, put

$$F_j(u,v)=\frac{a+jb}{t_j}+\frac{T}{t_j}(u+jv).$$

Every prime dividing $T$ divides the slope coefficient and not the constant term. Every other prime exceeds $k$, so the system has no local obstruction. The [prime-forms argument and original-quotient transfer](bacher-progression-words.md) furnish arbitrarily large pairs for which all $F_j$ are prime and all desired values hold. The rank equals $1+\Omega(t_j)$ in each row.

Conversely take an actual occurrence, with $x>T$, of a minimal vector $\boldsymbol h$. The shift argument shows its own residue pair modulo $T$ already passes both tests: a failure of the second gives strict improvement in at least one coordinate and no increase elsewhere. The pair must record exactly $\boldsymbol h$, as a smaller recorded vector would contradict minimality. The entire cofactor $D_j/t_j$ must therefore be prime for each $j$. For sufficiently large starts the converse also holds without any small-cofactor exceptions, by fixed-ray exclusion and the finiteness of the residue list.

Consequently, counting starts and positive steps with $1+x+(k-1)y\le X$, the number with vector $\boldsymbol h$ is asymptotic to

$$\frac{X^2}{2(k-1)T^2(\log X)^k}
\sum_{\substack{(a,b)\ \mathrm{kept}\\ (1+\Omega(t_j))_j=\boldsymbol h}}
\prod_p\frac{\mathbb P_{\mathbb F_p^2}(\text{every }F_j\ne0)}{(1-1/p)^k}.$$

The pairs of residues are disjoint. For each pair the [Green–Tao finite-complexity theorem](https://annals.math.princeton.edu/2010/171-3/p08) applies, using [Möbius–nilsequence orthogonality](https://annals.math.princeton.edu/2012/175-2/p03) and the [Gowers inverse theorem](https://arxiv.org/abs/1009.3998). The triangle for $(u,v)$ has area asymptotic to $X^2/[2(k-1)T^2]$. The strip $x\le X/(\log X)^{k+2}$ contains $o(X^2/(\log X)^k)$ lattice pairs even with no prime restrictions; outside it all $k$ prime logarithms are $(1+o(1))\log X$. Prime powers of exponent at least two contribute $O_{T,k}(X^{3/2}\log^{k+1}X)$ to the logarithmically weighted count. Every retained finite-place product is positive. In the definition of the minimum the start must escape to infinity; isolated small starts could themselves support one-dimensional families, contributing only $O(X)$ to the displayed count.

## Calculating the three-letter example

At $37$ the unique height-one index is $32$. Thus $37\mid Q(1+D)$ exactly when $37\mid D$ and $D\equiv31\bmod36$. If $37$ marks the two outer rows, then it divides their difference $2y$, hence also the middle increment. All three ranks are at least two when $x>37$. At rank exactly two each increment has the form $37q_j$ with $q_j$ prime. The conditions reduce to

$$q_0,\quad q_1=q_0+h,\quad q_2=q_0+2h\ \text{prime};\qquad
q_0\equiv31\bmod36,\quad h\equiv18\bmod36,\quad h>0.$$

There are **no exceptions** in this bijection. A prime cofactor $q>40$ could also divide its quotient only if $q\mid\operatorname{num}B_{38}$, by first-order Kummer at $1+37q\equiv38\bmod(q-1)$. But $B_{38}=19\cdot154210205991661/6$ and the second factor is prime, congruent to $25\bmod36$; neither factor is in the two required classes $13,31\bmod36$. The only smaller possible primes $13$ and $31$ do not divide their respective divided numerators at $1+37q$. Also $37^2$ never divides any Bacher quotient. Thus the middle value is exactly $1$ and the outer values are exactly $37$.

Write $q_0=31+36u,\ h=18+36v$. At 2 and 3 the local factors are $8$ and $27/8$. At $p\ge5$ the three zero lines meet in one point, giving $(p^2-3p+2)/p^2$ for the probability of avoiding all three and $1-1/(p-1)^2$ for the normalized factor. The parameter triangle has area asymptotic to $X^2/(4\cdot37^2\cdot36^2)$. Removing the $p=3$ factor from $\mathfrak C_2$ gives the coefficient $1/(144\cdot37^2)=1/197136$ above.

The [finite counter](bacher_prime_triples.py) verifies the rational $B_{38}$, its prime factor and the two small exceptions. It counts prime triples by intersecting bit sets, and cross-checks its result for $X=10\,000$ by evaluating the original divided Bernoulli numbers. The counts are:

| $X$ | Copies with ranks $(2,2,2)$ |
|---:|---:|
| $10^5$ | 93 |
| $10^6$ | 4,257 |
| $10^7$ | 222,383 |
| $10^8$ | 12,772,391 |

## The least total rank without enumerating lifts

For a fixed alphabet, return to the original alphabet modulus $L_0$ from the [word theorem](bacher-progression-words.md); it does not depend on $k$. For each pair of start and step residues $(x,y)\bmod L_0$ producing the desired word, and each $p^\gamma\parallel L_0$, set
$$\alpha=\min(v_p(x),\gamma),\qquad\beta=\min(v_p(y),\gamma),$$
with $v_p(0)=+\infty$. The minimum possible sum of the $k$ local valuations at this prime over lifts of the pair is as follows:

* If $\alpha<\beta$, it is $\alpha k$: all valuations are already fixed. If $\alpha=\beta=\gamma$, it is $\gamma k$: take $v_p(x)=\gamma$ and $v_p(y)>\gamma$.
* Otherwise $\beta\le\alpha,\ \beta<\gamma$. Write $P=p^{\gamma-\beta}$ and let $0\le c<P$ be the root of $(x+jy)/p^\beta\equiv0\bmod P$. Let $n_s=\#\{0\le j<k:j\equiv c\bmod p^s\}$ and $\lambda=n_{\gamma-\beta}$. The exact cost is
  $$\beta k+\sum_{s=1}^{\gamma-\beta}n_s+v_p(\lambda!).$$

To prove the last formula, the first $\gamma-\beta$ levels are prescribed. The $\lambda$ surviving indices are $j=c+iP$, $0\le i<\lambda$. After division by $p^\gamma$ their terms form an arithmetic progression with step prime to $p$. At each depth $s$ at least $\lfloor\lambda/p^s\rfloor$ terms are divisible by $p^s$, giving the factorial lower bound. Equality is attained by lifting the $p$-adic root from $c$ to $c-P$: in the surviving positions the extra valuations then equal $v_p(i+1)$ for $0\le i<\lambda$. One can retain a fixed unit $y/p^\beta$ and choose $x/p^\beta=(P-c)(y/p^\beta)$ locally. Only finitely many $p$-adic digits of this choice are needed for any given $k$.

Add these costs over $p\mid L_0$, add $k$ for the new primes, and minimize over the passing residue pairs. The result is the **exact minimum recurring total rank**. Indeed the rank test already showed that every sufficiently large-start realization dominates a vector in which every row has a new prime cofactor; on such a vector the local lower bounds apply. For the reverse inequality, impose the attaining lifts simultaneously by CRT. If enlarging to a closed modulus containing $k!$ introduces new primes, impose $x\equiv1,\ y\equiv0$ at each of them; they have zero cost. Increase the exponents until all local valuations have a free digit. The simultaneous prime-forms theorem then attains the computed total.

In a periodic profile, the set of passing $(x,y)\bmod L_0$ is fixed once $k\ge L_0$. The local costs divided by $k$ tend respectively to $\alpha,\gamma,$ or $\beta+1/(p-1)$. In the third case the error before division is $O_{p,\gamma}(\log(k+1))$, by the factorial formula. It follows that the minimal recurring total on the first $k$ positions is $\mu k+O_{L_0}(\log(k+1))$ for a **computable rational** $\mu$, the minimum of the appropriate sums plus one.

For an exact binary profile with $37$ precisely in one residue class modulo $e\mid666$, the answer is especially simple:

$$\mu=1+\tfrac12\mathbf 1_{9\mid e}+
\begin{cases}1/36,&37\mid e,\\1,&37\nmid e.\end{cases}$$

The increments are odd. At 3 the marker requires the unit residue $31\bmod9$. Unless $9\mid e$ the step is divisible by 3, so all increments are 3-units. When $9\mid e$ the step is a unit and the valuations contribute mean $1/2$. At 37 a mark requires a zero residue. If $37\nmid e$, both the step and the increments are multiples of 37. By making the step divisible by $37^2$ and the first increment exactly divisible by 37, every increment has valuation one. If $37\mid e$ the step is a unit, giving mean $1/36$. The all-$1$ profile has mean $1$. At exactly one full half-index period the minimal totals do not depend on the phase:

| Marker periods $e$ | Least total at $k=666$ | Limiting mean per term |
|---|---:|---:|
| $37,74,111,222$ | 684 | $37/36$ |
| $333,666$ | 1,014 | $55/36$ |
| $1,2,3,6$ | 1,332 | $2$ |
| $9,18$ | 1,662 | $5/2$ |

### Reproduction

~~~sh
uv run --with python-flint python bacher_prime_triples.py
python3 bacher_rank_cost.py
~~~

The [cost calculator](bacher_rank_cost.py) compares the local factorial formula with direct minimization on all residue pairs for five small prime powers and seven lengths. It computes the last table over every possible phase. The [Lean file](BacherAPRank.lean) proves the common shift, simultaneous divisibility and strict local cap, the primality condition for equality in the rank bound, and the factorial divisibility used in the local minimum. Append BacherAPWords, then BacherAPRank, after BacherExactOriginal in the [base replay](bacher-exact-range-lean.tar.gz). The analytic counting is separate from these kernel-checked declarations.
