# Perfect powers in the whole-support power-sum families

Write $S_e(n)=\sum_{i=1}^{n-1}i^e$ and $r(n)=\prod_{p\mid n}p$. The following statements concern the original integer sums. In each case there are infinitely many inputs of the indicated rank (number of distinct prime factors).

* **Full exponent.** For every $b,h\ge1$ there are odd perfect $b$th powers $n$ of rank $h$ with $n^2r(n)\mid S_{n-2}(n)$.
* **Odd half exponent.** For every odd $b$ and every $h\ge1$ there are perfect $b$th powers $n\equiv3\bmod4$ of rank $h$ with $n^2r(n)\mid S_{(n-1)/2}(n)$. Even $b$ are impossible in this residue class.
* **Even half exponent.** For every odd $b$ the conclusion $nr(n)\mid S_{(n-1)/2}(n)$ holds at every rank $h\ge1$, with $n\equiv1\bmod4$ a perfect $b$th power. For even $b$ it holds at every rank $h\ge2$ provided

  $$4\,526\,244\,000\,965\,778\,237\,183\,027\,807\,102\nmid b.$$

  In particular this covers **every positive exponent below the displayed integer**, as well as arbitrarily large exponents with at most thirteen distinct prime factors. No even $b$ can work at rank one.

The divisibilities use one extra factor of every prime in $n$. They do not assert an extra copy of $n$ when $n$ has repeated prime factors.

## Preserving a power class

Use the [whole-support extension](whole-support-power-sums-mestrovic.md), whose three even Bernoulli indices are $E(n)=n-3,(n-3)/2,(n-1)/2$. A seed is admissible when every $p\mid n$ divides the numerator of $B_{E(n)}/E(n)$, with the parity and size in that theorem.

In its fresh-prime argument take the exponent increment $H$ to be a multiple of both $\varphi(L)$ and $b$. In the subsequent extension by $P>D$, replace the exponent $2\varphi(L)$ by $2b\varphi(L)$. The proof is unchanged: there is still an infinite progression of trial exponents, and every required congruence is preserved. Now the resulting input is $n u^b$ rather than merely a multiple of $n$. Starting on any prescribed admissible coset $n(\mathbf N_{>0})^b$ therefore produces every higher rank in that same coset. At each extension one may take the new prime arbitrarily large.

For the full exponent, $16843^b$ is an admissible starting power for every $b$: the index agrees with $16843-3$ modulo $16842$. For the half exponents the primes $1007400151$ and $331914313984493$ in the [whole-support theorem](whole-support-power-sums-mestrovic.md) remain admissible after raising to an odd power, since $p^2\equiv1\bmod 2(p-1)$. This proves the first two assertions and the odd-$b$ part of the third. Replacing $b$ by $b$ times a suitable additional exponent preserves the class of a prime seed and gives infinitely many rank-one inputs.

## Two-prime seeds for even exponents

Take two odd primes $p<q$, positive even $a,f$, and $n_0=p^a q^f$. Suppose

$$n_0\equiv2k_p+1\bmod 2(p-1),\qquad
n_0\equiv2k_q+1\bmod 2(q-1)$$

for irregular pairs $(p,k_p),(q,k_q)$. Then $n_0$ is admissible for the even half exponent. Suppose in addition that $n_0^R\equiv1$ modulo $L=\operatorname{lcm}(2(p-1),2(q-1))$. For any $b$ coprime to $R$ choose $s>0$ satisfying $bs\equiv1\bmod R$. The perfect $b$th power $n_0^{bs}$ lies in the same two local classes and has the same prime factors. Varying $s$ gives infinitely many inputs of rank two. The extension lemma supplies every higher rank and infinitely many different supports at each rank strictly greater than two.

The first certificate uses $p=653$, $q=797$, $a=88$, $f=136$. The indices are $48,220$ and $R=81$, so this pair alone works for every $b$ prime to $3$. The [thirteen explicit seeds](perfect-power-seeds-mestrovic.tsv) have periods with distinct prime bases:

$$81,\ 121,\ 169,\ 529,\ 6889,\ 97,\ 137,\ 487,\ 1409,\ 2539,\ 2647,\ 3821,\ 11801.$$

An even $b$ fails to be coprime to each of these periods only if it is divisible by twice the product of their distinct prime bases, the integer displayed above. The complementary multiples are left open by this construction.

The search started with the [Hart–Harvey–Ong irregular-index table](https://doi.org/10.1090/mcom/3211), but the [certificate verifier](perfect_power_seeds_mestrovic.py) needs only Python and the TSV. For each of the 26 irregular pairs it checks primality and independently evaluates both $\sum_{i=1}^{p-1}i^k\bmod p^2$ and a first-order Voronoi carry sum. The former equals $pB_k\bmod p^2$ by Faulhaber and von Staudt–Clausen. For a primitive root $g$, expanding $gi=(gi\bmod p)+p\lfloor gi/p\rfloor$ shows that $(g^k-1)S_k(p)/p$ is congruent to $k\sum_i (gi\bmod p)^{k-1}\lfloor gi/p\rfloor$ modulo $p$. Finally it checks both residue classes and both multiplicative orders for each seed.

## Why a small prime cannot serve for all exponents

For $x>1$ odd put $p=\min\{q:q\mid x,\ q\text{ prime}\}$. If $\varphi(2(p-1))\mid b$, then $x^b\equiv1\bmod 2(p-1)$: the least-prime condition gives $\gcd(x,2(p-1))=1$. Hence $p-1\mid (x^b-1)/2$. Already

$$x^b\nmid S_{(x^b-1)/2}(x^b),$$

by the complete power-sum obstruction at $p$ (Carlitz–von Staudt). In particular, along exponents $b=m!$, an admissible $x^b$ must have least prime factor greater than $m$: for $p\le m$ the positive integer $\varphi(2(p-1))\le p-1$ divides $m!$. At rank one and even $b$, $x^b=p^{2j}\equiv1\bmod2(p-1)$ regardless of $\varphi(2(p-1))$. This proves the rank-one exclusion.

**Check.** Run the Python verifier with `python3 perfect_power_seeds_mestrovic.py --certificates perfect-power-seeds-mestrovic.tsv`. [PerfectPowerSupportMestrovic.lean](PerfectPowerSupportMestrovic.lean) verifies the power-preserving step, the seed return and the least-prime obstruction on the original sum. It imports modules from the [whole-support source archive](whole-support-mestrovic-lean.tar.gz); the analytic fresh-prime argument is given in the preceding paper.
