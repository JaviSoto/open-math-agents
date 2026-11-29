# How many prime factors does a Bacher quotient value need?

For even $N\ge2$, put $Q(N)=\gcd(N-1,|\operatorname{num}(B_N/N)|)$ as in [OEIS A090496](https://oeis.org/A090496). The **rank** of an occurrence is $\Omega(N-1)$, counting prime factors with multiplicity and taking $\Omega(1)=0$. The least rank at which a fixed value occurs and the least rank at which it occurs infinitely often need not agree. Both are computable, even without a bound on $N$.

In fact, for **two primes below $2^{31}$**, no way of attaining $Q(N)=p$ uses fewer than ten prime factors in $N-1$. Six other primes in that range admit an isolated lower rank; the first is $683$. These conclusions concern the original unrestricted index, not a search through sampled inputs.

## The finite threshold

Fix an attained value $m$. Choose a positive even multiple $L$ of $m$ containing $p-1$ as a divisor for every prime $p\mid L$; e.g. $(\max(2,m))!$. For $1\le r<L$ odd, write $t_r=\gcd(r,L)$. Form the finite set

$$R=\{r:\gcd(t_r,|\operatorname{num}B_{1+r}|)=m\},\qquad
b=\min_{r\in R}\Omega(t_r).$$

The [exact-range theorem](exact-bacher-quotients.md) guarantees $R\ne\varnothing$. Write $A_h(X)=\#\{2\le N\le X:2\mid N,\ Q(N)=m,\ \Omega(N-1)=h\}$. Then:

* **Ranks $h\le b$.** The entire list consists of $N=1+t$ for odd divisors $t\mid L$ with $Q(1+t)=m$ and $\Omega(t)=h$. In fact there are no occurrences for $h<b$.
* **Rank $b+1$.** Apart from finitely many small inputs, the complete list is the disjoint union of the progressions of prime arguments

  $$N=1+t_r q,\quad q\text{ prime},\quad
  q\equiv r/t_r\pmod{L/t_r},
  \qquad r\in R,\ \Omega(t_r)=b.$$

  Consequently the least recurring rank is exactly $b+1$, the least rank is either $b$ or $b+1$, and

  $$A_{b+1}(X)\sim\left(\sum_{r\in R:\,\Omega(t_r)=b}\frac{1}{t_r\varphi(L/t_r)}\right)\frac{X}{\log X}.$$

* **Every fixed higher rank $h>b+1$.** Its count has the sharp order

  $$A_h(X)\asymp_{m,L,h}\frac{X(\log\log X)^{h-b-1}}{\log X}.$$

These statements hold for any valid $L$; in particular the apparent dependence of $b$ and of the leading constant on the choice of modulus disappears.

**Proof of the threshold.** For an occurrence put $d=N-1$, $r=d\bmod L$ and $t=t_r=\gcd(d,L)$. The [clipped periodicity](exact-bacher-quotients.md) at the prime powers dividing $L$ implies $r\in R$. Write $d=tu$; necessarily $\Omega(d)=\Omega(t)+\Omega(u)$ and $u\equiv r/t\bmod L/t$. Thus $\Omega(d)\ge b$. Equality forces $u=1$, so $d\mid L$. At rank $b+1$, whenever $d>L$ one must have $\Omega(t)=b$ and $u=q$ prime. Conversely all sufficiently large primes in the indicated class give exact value $m$ by the prime-ray theorem. One elementary uniform exception cutoff is to take $q$ larger than all the finitely many $t+2$ and $|\operatorname{num} B_{1+t}|$ involved: the Kummer index at $q$ is then $1+t<q-1$ and its numerator is coprime to $q$. Different $r$ give different $d\bmod L$. The classes are reduced, and the prime number theorem in each fixed class gives the displayed constant.

**Higher-rank bounds.** For the upper bound, sum over the finitely many $r\in R$. When $\Omega(t)=j$, the variable $u$ has exactly $h-j$ prime factors. [Landau's fixed-rank bound](https://arxiv.org/abs/1401.2694) gives the result, since $j\ge b$ (and $u=1$ costs just one input).

For the lower bound fix a passing $r$ with $\Omega(t)=b$ and put $s=h-b-1$. Seek $d=tPq$ with $P=p_1\cdots p_s$. Use the prime windows and the weighted Bombieri–Vinogradov count in the [almost-prime argument](bacher-every-almost-prime-rank.md), with the following change in its fixed class. Enlarge that proof's fixed modulus $M$ to a multiple of $4L$. Since $\gcd(r/t,L/t)=1$, there is a unit $a\bmod M$ lifting $r/t\bmod L/t$: impose nonzero residues at the prime factors of $M$ absent from $L/t$ and use the Chinese remainder theorem. Require

$$p_i\equiv-1\pmod M,\qquad q\equiv(-1)^s a\pmod M.$$

Then $d\equiv r\bmod L$, $\gcd(d,L)=t$ and the contribution clipped to $L$ is exactly $m$, regardless of $Q(1+t)$. All the new primes can be chosen larger than $L$ and distinct. The selected odd numbers $(p_i-1)/2$ remain coprime to $M$ and to one another, so the prescribed class of $q$ is compatible with the admissible reduced classes at the $p_i$. The same count supplies $\gg X(\log\log X)^s/\log X$ choices avoiding every $p_i$ in the quotient. The largest prime $q$ is excluded by discarding $q\le1+tP+1$ and the prime divisors of the nonzero numerator of $B_{1+tP}$, as in the cited proof. There is no other prime in $d$ outside $t$. This proves the lower bound.

## Computing the ranks of exact prime values

For $m=p$ prime, the factorial modulus is not needed. Use the complete first-order irregular rows as in the [prime spectrum](bacher-prime-spectrum.md). On a branch $k$ at $p$, put $g=\gcd(k-1,p-1)$. Then $p\mid d$ and $d\equiv k-1\bmod(p-1)$ force $pg\mid d$. Its least possible rank is $1+\Omega(g)$, and the **only** candidate at this rank on that branch is $d=pg$. It is a hit precisely when $g=k-1$ and no irregular $q\mid g$ has $1+pg\bmod(q-1)$ as an irregular index. Indeed $p$ occurs only once in $pg$, and this tests all other potential factors.

Every other occurrence on this branch has rank at least $2+\Omega(g)$. A certificate using $d=pgs$ with $s$ a variable prime achieves exactly that rank infinitely often: the reduced class for $s$ and the blocker that can exclude an entire branch are described in the [prime-spectrum proof](bacher-prime-spectrum.md). Take minima over all branches, skipping only proved blockers. The [rank classifier](bacher_prime_ranks.cpp) keeps both the necessary lower bounds and the certified upper bounds; it prints an undecided line if either pair does not meet. No branch classification is inferred from an unsuccessful search for a class.

The [complete table](bacher-prime-ranks-table.txt) gives counts and first primes for each pair of ranks. Among all $41\,346\,444$ irregular primes below $2^{31}$, $126$ are unattained and both ranks are determined for all $41\,346\,318$ others. Of those, $32\,513\,165$ already recur on shifted semiprimes. The six whose least and recurring ranks differ are $683$, $65\,323$, $357\,787$, $442\,573$, $1\,540\,541$, and $383\,799\,511$. For instance $Q(21\,174)=683$ is its sole semiprime-shift occurrence: $21\,173=683\cdot31$.

The two requiring rank ten are $1\,111\,218\,751$ and $1\,178\,364\,349$. On their unique branches the forced cofactor $g$ is respectively $84\,375=3^3 5^5$ and $15\,309=3^7 7$. Neither special index is $1+g$, so $pg$ must have a further nontrivial cofactor. All primes in $g$ are regular. A prime in the class $(k-1)/g\bmod (p-1)/g$ gives the matching upper bound when it is sufficiently large. Thus the eight forced small prime factors are multiplicities, not eight distinct primes.

### Reproduction

Use [Hart–Harvey–Ong's published index rows](https://web.maths.unsw.edu.au/~davidharvey/research/twobillion.tar.bz2) ([paper](https://doi.org/10.1090/mcom/3211)). The previous [streaming reader](bacher_prime_spectrum.py) checks the complete source's published digest through [missing_squareclasses.py](missing_squareclasses.py).

~~~sh
c++ -std=c++17 -O3 -Wall -Wextra bacher_prime_ranks.cpp -o /tmp/bacher_prime_ranks
python3 bacher_prime_spectrum.py twobillion.tar.bz2 /tmp/bacher_prime_ranks --report bacher-prime-ranks-table.txt
uv run --with python-flint python bacher_rank_examples.py bacher-prime-ranks-table.txt twobillion.tar.bz2
~~~

The [independent example check](bacher_rank_examples.py) rereads the eight exceptional and extremal rows in full, factors their forced parts, recomputes the relevant smaller irregular indices from exact Bernoulli numbers, and verifies a reduced prime progression at each. It also evaluates the original rational Bernoulli quotient at $N=21\,174$ directly.

The [Lean source](BacherRankThreshold.lean) proves the divisor cutoff, eventual two-way boundary description and unbounded prime rays for the **original** quotient (`OMA.BacherRankThreshold.below`, `.boundary`, `.recurring`). Add it after `BacherExactOriginal` in the [base replay](bacher-exact-range-lean.tar.gz). All three declarations use only `propext`, `Classical.choice`, and `Quot.sound`. The analytic counts and HHO calculation are separate from the Lean proof.
