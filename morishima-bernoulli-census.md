# The exact Bernoulli valuation at primes dividing the index

Let $B_N$ denote the usual Bernoulli number and $v_p$ the valuation of a nonzero rational, normalized by $v_p(p)=1$. For **every even $N\ge2$**, and **every prime $p<163{,}577{,}857$ dividing $N$**, the following formula holds. Put $k=N\bmod(p-1)$:

$$
v_p(B_N)=
\begin{cases}
-1 & k=0,\\
v_p(N)+1 & k\ne0\text{ and }p\mid\operatorname{num}(B_k),\\
v_p(N) & \text{otherwise.}
\end{cases}
$$

In particular, if $(p,k)$ is an irregular pair in this range, $v_p(B_{kp})=2$, as conjectured by Morishima. More generally $v_p(B_{kp^a})=a+1$ for every $a\ge1$. It is the **prime**, not the Bernoulli index, that is bounded here.

A companion conclusion holds up to $2^{31}$: if $p\mid N-1$, the same three lines apply with $v_p(N)=0$. Thus every prime below $2^{31}$ in $\gcd(N-1,\lvert\operatorname{num}(B_N)\rvert)$ has multiplicity one. Also, for every irregular pair $(p,k)$ with $p<2^{31}$, $v_p(B_k)=1$; hence the preceding tower formula includes $a=0$ in its stated range. These companion conclusions use the individual nonvanishing checks already reported by Hart, Harvey and Ong.

## Which second digit is required?

The case $k=0$, including $p=2,3$, is von Staudt–Clausen. Otherwise the divided number $\widehat B_e=B_e/e$ is $p$-integral on the even branch $e\equiv k\bmod(p-1)$. By Kummer's congruence modulo $p$ it is a unit throughout a regular branch. On an irregular branch ($p\ge37$, $k\ge4$), put

$$e_j=k+j(p-1),\qquad \alpha_j=\frac{\widehat B_{e_j}}p\bmod p.$$

The generalized Kummer congruences imply $\alpha_{j+2}-2\alpha_{j+1}+\alpha_j=0\bmod p$, hence $\alpha_j=\alpha_0+j(\alpha_1-\alpha_0)$ for all $j\ge0$. This is the $n=1$ case of [Kellner, Proposition 2.7 and its proof](https://arxiv.org/pdf/math/0409223#page=5). The factor $1-p^{e_j-1}$ in the Kummer congruences is $1\bmod p^2$ here. For $p\mid N=e_j$ we need $j\equiv k\bmod p$, so the required test is **$\alpha_k\ne0$**. For $p\mid N-1$ it is $\alpha_{k-1}\ne0$.

Write $H_{e-1}=\sum_{a=1}^{(p-1)/2}a^{e-1}$ and let $s=H_{k-1}/p\bmod p$, $t=H_{k+p-2}/p\bmod p$ be the two published half-sum digits. The exact conversion factor is

$$u_k=2^{1-k}-2\bmod p,\qquad s=u_k\alpha_0,\quad t=u_k\alpha_1.$$

Indeed Faulhaber's formula gives $H_{e-1}=(B_e((1+p)/2)-B_e)/e$. Expand about $1/2$. Since $B_e(1/2)=(2^{1-e}-1)B_e$, the constant term is $(2^{1-e}-2)\widehat B_e$. The linear term vanishes since $B_{e-1}(1/2)=0$. The quadratic term is divisible by $p^2$: $B_{e-2}(1/2)$ is $p$-integral since $k\ne2$. For Taylor index $h\ge3$ the remaining summand is $\binom{e-1}{h-1}(p/2)^h B_{e-h}(1/2)/h$, whose valuation is at least $h-v_p(h)-1\ge2$ by von Staudt–Clausen. Thus reduction modulo $p^2$ followed by division by $p$ gives the conversion above. In particular, division by the Bernoulli **index** has not been treated as division by a unit at $e=kp$.

If $2^k\ne1\bmod p$, then $u_k$ is a unit. The respective nonvanishing tests for $N\equiv0,1\pmod p$ are therefore

$$s+k(t-s)\ne0,\qquad s+(k-1)(t-s)\ne0\pmod p.$$

The second expression, but not the first, is the $(2-k)s\ne(1-k)t$ test of [Hart–Harvey–Ong, §7](https://arxiv.org/pdf/1605.02398#page=13). Their $s\ne0$ test likewise gives $v_p(B_k)=1$. Their published computations cover $p<2^{31}$ apart from the five half-sum degeneracies. For the first expression we evaluated all **4,578,571 distinct irregular pairs** below $163{,}577{,}857$, using the [Buhler–Harvey numerical tables](https://people.reed.edu/~jpb/bernoulli/) and [the completed half-sum supplement](completed-half-sum-table-mestrovic.md). There were no zeros outside the degeneracies.

## Five exceptional half-sums

When $2^k=1\bmod p$, $s=t=0$ gives no valuation information. The [complete-sum moment formula](exceptional-rows-mestrovic.md) instead gives $S_e(p)/p^2\equiv-ec+\binom e2D\bmod p$, with $c=C/p\bmod p$. Apply this only at $e=k$ and $e=k+p-1$, neither divisible by $p$. In these cases Faulhaber's formula gives $S_e(p)\equiv pB_e\bmod p^3$: the odd Bernoulli term vanishes, the $B_{e-2}$ term is $p$-integral before its factor $p^3$, and terms of order $h\ge4$ have valuation at least $h-v_p(h)-1\ge3$. Division by $e$ is now legitimate. These two evaluations and affine interpolation give

$$\alpha_j=-c+(k-j-1)D/2\bmod p.$$

| $p$ | $k$ | $\alpha_k$ ($N\equiv0$) | $\alpha_{k-1}$ ($N\equiv1$) | $\alpha_0$ ($N=k$) |
|---:|---:|---:|---:|---:|
| 130811 | 52324 | 113879 | 115171 | 87200 |
| 599479 | 359568 | 594742 | 108714 | 596918 |
| 2010401 | 1234960 | 2008864 | 1437091 | 378415 |
| 355011619 | 280274852 | 353932254 | 87375212 | 344506867 |
| 358350581 | 232032460 | 196167538 | 208343354 | 357034562 |

Only the first three of these five enter the continuous Morishima range. All five enter the two-billion companion statement.

## Prior work and reproduction

[Kellner, Theorem 8.1 and Remark 8.3](https://arxiv.org/pdf/math/0409223#page=35) gives the successive-digit criterion and reports earlier checks of this specific Morishima condition by Yamaguchi ($p<5500$) and Johnson ($p<8000$); see also [Johnson's paper](https://doi.org/10.1090/S0025-5718-1974-0347727-0) and [Kellner's tower formulation](https://www.bernoulli.org/~bk/pdivbn.pdf). Wagstaff's higher-order computations reached $125{,}000$ (Kellner, Remark 2.8). The larger Buhler–Harvey and Hart–Harvey–Ong computations supplied the irregular pairs and cyclotomic checks on which this census relies. A bound for nonsingularity of the branch or for $p^2\nmid B_k$ is a different statement: neither suffices on its own to exclude $p^3\mid B_{kp}$.

Build [the full-sum program](teich_moments_mestrovic.cpp) and keep [its driver](teich_moments_mestrovic.py) beside [the census script](morishima_census.py).

~~~sh
c++ -O3 -std=c++17 teich_moments_mestrovic.cpp -o /tmp/teich_moments
python3 morishima_census.py census To163.gz buhler-harvey-missing-half-sums.tsv.gz /tmp/teich_moments
uv run --no-project --with python-flint==0.9.0 python morishima_census.py control /tmp/teich_moments
~~~

The authenticated inputs contained 4,610,523 irregular records including repetitions. The SHA-256 of the distinct sorted identifiers $(p\ll28)\mathbin{\mathrm{OR}} k$, encoded as unsigned eight-byte big-endian integers, was `0512f16bb3bfc4ac4b550772a1020de6e050cf3b3333e3fc77f9725f637940ad`. The [coverage audit](completed-half-sum-table-mestrovic.md) compared the first-order indices with the independent HHO distribution. The optional FLINT control independently evaluated 28 exact rational Bernoulli numbers and checked the normalized second digits, including $B_{32\cdot37^2}$ and both calibration indices at the first degenerate prime. The full census is external arithmetic; the complete-sum moment identity has a [separate Lean proof](TeichMomentsMestrovic.lean).
