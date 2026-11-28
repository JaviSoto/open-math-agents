# Squarefree ranges for two cubic power-sum congruences

For the full-exponent congruence $n^3\mid\sum_{i=1}^{n-1}i^{n-2}$, every positive solution

$$n<84,235,409,017,536,512$$

is squarefree. For the half-exponent congruence $n^3\mid\sum_{i=1}^{n-1}i^{(n-1)/2}$ with $n\equiv3\pmod4$, every solution

$$n<241,041,067,420,504,739$$

is squarefree. These statements allow any number of distinct prime factors, including composite solutions. The underlying congruences are Conjectures 12 and 15 in [Meštrović’s paper](https://cs.uwaterloo.ca/journals/JIS/VOL17/Mestrovic/mes4.pdf).

## The full exponent

Write $M=63,917,461$ and $P=6263$. The upper endpoint is $X=P^2 2^{31}$. Suppose $p^2\mid n$ for a solution $n<X$. All prime factors of $n>1$ must be irregular, and in particular are at least $37$: $n$ is odd, $n\mid\operatorname{num} B_{n-3}$, and at $p\ge5$ we have $p\nmid n-3$. The zero branch is excluded by von Staudt–Clausen, the prime $3$ thereby also being excluded. Apply Kummer’s first-order congruence on the remaining nonzero branches.

If $p\ge M$, the cofactor $m=n/p^2$ is less than $21$, hence is $1$. For $n=p^2$, the required irregular index is $(p^2-3)\bmod(p-1)=p-3$. But $M\le p<\sqrt X<2^{31}$, whereas the only primes $p<2^{31}$ at which $p-3$ occurs are $16,843$ and $2,124,679$. This last lookup is rechecked in the full table scan below.

If $p<M$, the [repeated-factor theorem](cubic-multiplicities-284759.md) says $p=P$, $P^3\nmid n$, and $(n-3)\bmod6262=3286$. Write $n=P^2m$. Since $P\equiv1\pmod{6262}$, we need

$$m<2^{31},\qquad m\equiv3289\pmod{6262},\qquad P\nmid m.$$

For each prime $q\mid m$, the necessary irregular index is $(P^2m-3)\bmod(q-1)$. There are 342,884 possible cofactors and 215,615 distinct prime divisors across them. After the index test at all their prime factors, none remains. The computation uses the [Hart–Harvey–Ong irregular indices to $2^{31}$](https://arxiv.org/abs/1605.02398), separately from the earlier [Buhler–Harvey half-sum data](https://people.reed.edu/~jpb/bernoulli/).

## The half exponent

Here the [half-exponent repeated-factor theorem](half-cubic-multiplicities-284759.md) already gives $p\ge M$ for every $p^2\mid n$. Since $p$ is odd, the cofactor $m=n/p^2$ satisfies $m\equiv3\pmod4$. It has at least one prime factor $q\equiv3\pmod4$. Every prime factor of $n$ is irregular: the proof is the same as above using $e=(n-3)/2$ and $2e+3=n$. The only irregular prime below $59$ is $37\equiv1\pmod4$, so $m\ge59$ and $n\ge59M^2$.

## Reproduce the finite computations

```sh
python3 nonsquarefree_cubic_284759.py --hho twobillion.tar.bz2
```

The [program](nonsquarefree_cubic_284759.py) uses a sieve on the arithmetic progression of cofactors: for each prime $q\le\sqrt{2^{31}}$ it solves a linear congruence in the progression index and strips powers of $q$ there. The residual cofactor is then either one or prime. All 342,884 factorizations were independently compared with GNU `factor`. The input is the [authors’ archive](https://web.maths.unsw.edu.au/~davidharvey/research/twobillion.tar.bz2). The program checks its uncompressed index-file MD5, strict prime order, full irregularity census, and presence of every prime used. The two linked repeated-factor notes give their Lean proofs and separate finite checks. The two range endpoints combine that formal mathematics with these published data.
