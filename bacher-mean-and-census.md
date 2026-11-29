# Counting the prime factors of Bacher's quotient

Let $Q(N)=\gcd(N-1,|\operatorname{num}(B_N/N)|)$ for positive even $N$, the numerator ratio in [A090496](https://oeis.org/A090496). Write $\omega(s)$ for the number of distinct prime factors of $s$. The exact histogram through one trillion is:

| $\omega(Q(N))$ | Number of even $N\le10^{12}$ |
|---:|---:|
| 0 | 497,981,870,572 |
| 1 | 2,015,409,311 |
| 2 | 2,718,371 |
| 3 | 1,746 |
| $\ge4$ | 0 |

Thus $Q(N)=1$ at exactly **99.5963741144%** of these 500 billion inputs. All quotient values in this range are [squarefree](bacher-squarefree-10e22.md); hence the second line counts prime values. The weighted total is $2\,020\,851\,291$ distinct prime incidences. Below we also give an unconditional formula for the first moment at arbitrary cutoffs. The finite frequency need not be its limiting frequency.

## The first moment from ordinary irregular indices

Let $i(p)$ be the usual irregularity index: the number of even $k\in[2,p-3]$ with $p\mid\operatorname{num} B_k$; put $i(2)=0$. Then

$$
\frac{1}{\lfloor X/2\rfloor}
 \sum_{\substack{2\le N\le X\\2\mid N}}\omega(Q(N))
=2\sum_{p\le\sqrt X}\frac{i(p)}{p(p-1)}
+O\!\left(\frac{\log\log X}{\log X}\right).
$$

In particular the mean has a limit in $[0,+\infty]$. It is bounded if and only if $\sum_p i(p)/p^2<\infty$; in the convergent case the limit is $2\sum_p i(p)/[p(p-1)]$. Under that same convergence criterion, every individual level $Q(N)=m$ has a natural density among even inputs, and those densities sum to one. We do not assume an average order for $i(p)$.

**Proof.** Write $d=N-1$. Each irregular $(p,k)$ contributes precisely on

$$d\equiv p(k-1)\pmod{p(p-1)}.$$

Indeed $p\mid d$ and $N\equiv k\bmod(p-1)$ are exactly the [first Kummer conditions](https://arxiv.org/pdf/math/0410297#page=4), and the displayed class is odd. The zero branch has $p$ in the Bernoulli denominator, not its numerator. Distinct $k$ at $p$ give disjoint classes. Thus the small primes $p\le\sqrt X$ contribute $X\sum i(p)/[p(p-1)]$ with error $O(\sum_{p\le\sqrt X}i(p))=O(X/\log X)$ by $i(p)<p$ and the elementary Chebyshev bound.

At a contributing $q>\sqrt X$ put $d=tq$. If $t\le\sqrt X/\log X$, then for large $X$ the Kummer index at $q$ is the fixed even integer $t+1<q-1$. Hence $q\mid\operatorname{num}B_{t+1}$. This nonzero numerator has logarithm $O(t\log(2t))$: use Euler's formula for $|B_{t+1}|$ and von Staudt–Clausen's denominator bound $(t+2)!$. Each eligible $q$ has $\log q>(\log X)/2$. There are $O(t)$ such primes for each $t$, so these cases contribute $O(X/\log^2 X)$ in all. The remaining $q$ lie in $[\sqrt X,\sqrt X\log X]$. In this interval $\sum_q1/q\ll\log\log X/\log X$ by dyadic decomposition and Chebyshev's bound. Counting at most $X/q$ multiples of each gives the claimed error.

For the density assertion, the proportion of inputs having a contributing prime larger than $Y$ is bounded in upper limit by $2\sum_{p>Y}i(p)/[p(p-1)]$: subtract the finitely many fixed prime contributions from the mean and use the union bound. The part of $Q$ supported on $p\le Y$ takes only finitely many values and is periodic by the [finite local heights](bacher-local-heights.md) and their branch conditions. Under convergence the omitted proportion tends to zero. Thus its finite distributions converge in total variation and give the asserted probability distribution on the positive integers.

**Link with Meštrović's cubic test.** For odd $n\ge7$ put $C(n)=\gcd(n,|\operatorname{num}B_{n-3}|)$. The full cubic test is [equivalent to $C(n)=n$](cubic-tests-284759.md). Averaged over odd $7\le n\le X$, the mean $\omega(C(n))$ has **the same formula with the same error order**. At $p\ge5$ put $n=pt$; then $p\nmid n-3$, and each irregular index gives the single odd class $n\equiv p(k+3)\bmod p(p-1)$. At $p=3$ the numerator never contributes by von Staudt–Clausen. For large $q$ the comparison numerator is $B_{t-3}$ when $t\ge5$ and $q>t+2$. The finitely many smaller $t$ account for only $O(X/\log X)$ inputs. This shares the first moment, but does not equate the two distributions or count full cubic successes.

## Reproducing the trillion-input census

We use the complete [Hart–Harvey–Ong survey](https://doi.org/10.1090/mcom/3211) for $p<2^{31}$. For an unlisted larger prime to contribute there must be $p(k-1)<10^{12}$ and $p\mid\operatorname{num} B_k$. All factors through $k=206$ are given by the [verified Bernoulli numerator factorizations](https://oeis.org/A326727/b326727.txt). For $k\ge208$,

$$1+(k-1)p^2\le1+10^{24}/207<10^{22}.$$

These candidate pairs are therefore already contained in the independently checked [large-prime branch list](bacher-squarefree-10e22.md). Across both sources exactly eight pairs beyond HHO can contribute through $10^{12}$. Every large prime here admits only its first input, since $p(p-1)>10^{12}$.

The [counter](bacher_histogram.cpp) splits the recorded primes at $B$. For the small primes it counts all single progression lengths by integer division. To correct multiple counts it solves each pair of the small congruences in the cofactor $h=d/(pq)$ by CRT. If $d$ appears $a$ times in this pair list it has exactly $j$ small marked primes with $\binom j2=a$; the program checks the triangular-number identity before updating the histogram. For each larger marked prime $p>B$, it lists the short progression of its cofactors $t=d/p$, factors $t$, and tests every earlier prime divisor $q<p$ of $t$ against the recorded irregular indices. If exactly $j$ earlier primes qualify, this incidence moves one index from bin $j$ to bin $j+1$. Thus higher-order collisions are accounted for without an independence assumption or assumed upper bound on $j$.

The [driver and controls](bacher_histogram.py) authenticate the full input files, compute the post-survey pairs, and offer an independent small-range check. An ordinary factor-every-increment pass through $2\,000\,000$ gave $995\,979$, $4\,015$, and $6$ inputs with zero, one, and two marked primes respectively. This matched the compressed count at three different splits. It also matched all $2\,500$ original rational Bernoulli quotients through $5\,000$. The trillion-input census was run at splits $25\,000$ and $65\,000$, which assign different parts of the calculation to the CRT and cofactor methods. The stated histogram sums to exactly $5\cdot10^{11}$; weighting its bins also reproduces the direct total of all progression lengths.

~~~sh
curl -fLo b326727.txt https://oeis.org/A326727/b326727.txt
c++ -O3 -Wall -Wextra -std=c++17 bacher_histogram.cpp -o /tmp/bacher_histogram
uv run --with python-flint python bacher_histogram.py /tmp/bacher_histogram --controls
uv run --with python-flint python bacher_histogram.py /tmp/bacher_histogram \
  --archive twobillion.tar.bz2 --factors b326727.txt --split 25000
~~~

The required [archive](https://web.maths.unsw.edu.au/~davidharvey/research/twobillion.tar.bz2), [authenticated reader](missing_squareclasses.py), [factor-table reader](bacher_square_candidates.py) and [large-prime rows](bacher_square_rows.txt) are the same as in the linked computations. The [Lean source](BacherMeanBlocks.lean) proves the complete- and partial-period count at an arbitrary cutoff for the **original** quotient, in terms of its marked branches (`OMA.BacherMeanBlocks.counting`). It uses the three standard axioms; the census and analytic tail estimate are not performed in Lean. To replay, append `BacherLocalHeight` and `BacherMeanBlocks` after `BacherExactOriginal` in the [source archive](bacher-exact-range-lean.tar.gz).
