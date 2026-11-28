# On fixed prime support, cubic solutions form a semilinear set

Let $P=\{p_1,\dots,p_r\}$ be any finite set of primes. Write $n(\mathbf a)=\prod_i p_i^{a_i}$ with $a_i\ge1$. For each of the following tests separately, the set of exponent vectors $\mathbf a$ that pass is a **finite union of Cartesian products of singletons and one-sided arithmetic progressions**:

* $n^3\mid\sum_{j=1}^{n-1}j^{n-2}$ (Meštrović’s Conjecture 12).
* $n\equiv3\pmod4$ and $n^3\mid\sum_{j=1}^{n-1}j^{(n-1)/2}$ (Conjecture 15).

In particular, if either test has infinitely many solutions with exactly this support, then it has infinitely many with **all exponents but one fixed**: $m p^{a+jt}$ passes for every $j\ge0$ with fixed $m,p,a,t$ and $t\ge1$. This shape theorem has no bound on the primes, does not depend on an irregular-index table, and does not assume nonsingularity of any $p$-adic zero. It does not give an algorithm for detecting which coordinate has no upper bound.

## Splicing prime powers from different solutions

For the two tests respectively set $e(n)=n-3$ or $e(n)=(n-3)/2$. On the required parity class, each test is equivalent to $n\mid\operatorname{num}B_{e(n)}$. The small inputs and the exclusions of $p=2,3,5$ are as in the [full-exponent](cubic-multiplicities-284759.md) and [half-exponent](half-cubic-multiplicities-284759.md) criteria. If $P$ contains an excluded prime, the solution set is empty. We can therefore assume all $p\in P$ are at least $7$. The empty support is immediate.

Set $M=4\operatorname{lcm}_{p\in P}(p-1)$, and fix a residue $c\pmod M$ allowed by the parity requirement. For each $p\in P$, let $A_{p,c}$ be the set of positive integers $a$ for which there exists a solution $N$ on this support, with $N\equiv c\pmod M$ and $p^a\mid N$. This set is empty, an initial segment $\{1,\ldots,b\}$, or all positive integers. Its definition alone does **not** guarantee that exponents coming from different witnesses can be combined. The Kummer congruence does.

Suppose $n=\prod_{p\in P}p^{a_p}\equiv c\pmod M$ and $a_p\in A_{p,c}$ for each $p$. Choose a possibly different witness $N_p$ for each coordinate. Since $p^{a_p}$ divides both $N_p$ and $n$, their Bernoulli indices agree modulo $p^{a_p-1}$. They agree modulo $p-1$ as well: in the half-exponent case $M$ is divisible by $2(p-1)$. Thus the two indices agree modulo $\varphi(p^{a_p})$. Both are positive even integers prime to $p$, neither divisible by $p-1$. For the latter assertion, the witness has $p\mid\operatorname{num}B_{e(N_p)}$ and hence $p-1\nmid e(N_p)$ by von Staudt–Clausen; the congruence transfers the nonzero branch to $n$. For the unit assertion, use $e\equiv-3$ or $-3/2\pmod p$. The irrelevant small indices, should any arise, can also be removed at the start: the existence of a witness makes every prime in $P$ irregular and therefore at least $37$.

The order-$a_p$ [Kummer congruence](https://arxiv.org/abs/math/0409223) gives
$$p^{a_p}\mid\operatorname{num}B_{e(N_p)}
\quad\Longrightarrow\quad p^{a_p}\mid\operatorname{num}B_{e(n)}.$$
The Euler correction factors $1-p^{e-1}$ are units and the indices are units; alternatively use the [finite-sum transfer](PrimePowerMestrovicOriginal.lean). Doing this separately at every prime proves $n\mid\operatorname{num}B_{e(n)}$, hence $n$ is a solution. Conversely any solution of residue $c$ supplies its own witness at every coordinate.

## Removing the residue condition

For each $p\in P$, the sequence $p^a\pmod M$ is eventually periodic: multiplication by $p$ acts on the finite residue set, even when $p\mid M$. The inverse image of a fixed residue under this sequence is therefore a finite union of singletons and arithmetic progressions. Intersecting it with $A_{p,c}$ preserves that property.

Enumerate the finitely many choices of residues $r_p\pmod M$ with $\prod_p r_p\equiv c\pmod M$. For each choice take the product of the one-coordinate sets $\{a\in A_{p,c}:p^a\equiv r_p\pmod M\}$. By the splicing argument their union is exactly the solution set in this residue class. There are only finitely many $c$, proving the result. If the union is infinite, at least one product contains an infinite coordinate progression; fixing all its other coordinates proves the assertion about $m p^{a+jt}$.
