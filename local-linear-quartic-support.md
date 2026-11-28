# The allowed multiplicities at a prime in Meštrović’s quartic tests

Fix a prime $p\ge5$ and one even residue class $k\pmod{p-1}$ for the Bernoulli index. There are two constants $U,V\in\mathbb Z_p$ on each nonzero class $k$, independent of the exponent $a$ and of the other factors of $n$. The local test for an integer $n=p^aw$ with $a\ge1$ and $p\nmid w$ is exactly

$$U+Vp^aw\equiv0\pmod{p^{2a}}.$$

This applies separately to the two tests from [Meštrović’s 2014 paper, Conjectures 13 and 16](https://cs.uwaterloo.ca/journals/JIS/VOL17/Mestrovic/mes4.pdf):

| Test | Inputs | Power sum | Bernoulli index $e$ |
|---|---|---|---|
| 13 | odd $n\ge5$ | $n^4\mid\sum_{j=1}^{n-1}j^{n-2}$ | $n-3$ |
| 16 | $n\ge5$, $n\equiv1\pmod4$ | $n^3\mid\sum_{j=1}^{n-1}j^{(n-1)/2}$ | $(n-1)/2$ |

The [full-exponent proof](quartic-bernoulli-284760.md) and [half-exponent proof](ConjectureSixteen.lean) identify the original tests with $n^2\mid\operatorname{num} B_e$. Apply the displayed linear congruence at *every* prime dividing $n$. The zero branch $k=0$ always fails since $v_p(B_e)=-1$ by von Staudt–Clausen. This also excludes the prime 3, since $e$ is even. The input restrictions remove 2.

### Which exponents survive?

Write $A=v_p(U)$ and $B=v_p(V)$, with valuation $+\infty$ at zero. Every $a$ with $2a\le A$ and $a\le B$ passes for **every unit** $w$. Apart from this initial interval, there is at most **one** possible exponent. It exists precisely when $A,B$ are finite and $a=A-B\ge1$ has $a>B$. At that exceptional exponent the allowed units form **one** residue class:

$$ w\equiv -(U/p^A)(V/p^B)^{-1}\pmod{p^{2a-A}}.$$

These descriptions are local to a branch: the actual integer must still have index $e\equiv k\pmod{p-1}$ and pass its other prime tests. To see the classification, compare the valuations $A$ and $a+B$ of the two terms. If both are at least $2a$, every unit passes. If either falls below $2a$, cancellation requires $A=a+B<2a$. Dividing by $p^A$ then gives the displayed single class. In particular, arbitrarily large accepted exponents at this prime on this branch require $U=V=0$, and these equalities make its local test automatic for *every* positive exponent.

### Why the linear congruence is exact

[Rosen, Proposition 2.1](https://doi.org/10.1142/S1793042118501129) ([author’s PDF, pp. 4–5](https://julianrosen.net/pdf/Rosen_2018_A_general_family_of_congruences_for_Bernoulli_numbers.pdf)), supplies a convergent power series $f_k(X)=\sum_{i\ge0}c_i X^i$ on $\mathbb Z_p$ with $f_k(e)=(1-p^{e-1})B_e$. Its coefficients tend to zero. For a nonzero $k$, $c_0=0$, and every coefficient is integral: the proposition gives $v_p(c_i)\ge i-1$ for $1\le i\le p-2$ and $v_p(c_i)\ge i(p-2)/(p-1)-2$ thereafter. With $p\ge5$ the latter bound is nonnegative for $i\ge3$.

Write $e=x_0+tn$, with $(x_0,t)=(-3,1)$ in test 13 and $(-1/2,1/2)$ in test 16. Put $U=f_k(x_0)$ and $V=t f'_k(x_0)$. For each monomial its value at $x_0+tn$ differs from its constant and linear terms by an element of $n^2\mathbb Z_p$. The coefficients and binomial coefficients are integral, and $n^2\mathbb Z_p$ is closed, so the same holds for the convergent sum. Finally $e\ge2$, so $1-p^{e-1}$ is a unit. Testing whether $p^{2a}$ divides the reduced numerator is equivalent to testing whether $f_k(e)\in p^{2a}\mathbb Z_p$. This proves the assertion, without assuming simple zeros of any $p$-adic $L$-function.

### One modulus for every integer on a fixed support

For any prescribed finite prime support $P$, **there is an ordinary integer $M>0$ such that each original test, on eligible integers of exact support $P$, depends only on $n\bmod M$.** First record $n\bmod 4\prod_{p\in P}(p-1)$ to identify the parity and every index branch, including the half exponent. Branches with $U=V=0$ need no further modulus. For any other branch there is a finite largest locally possible exponent (or none). If this largest exponent is $b\ge1$, $n\bmod p^{2b+1}$ suffices: it distinguishes each exponent at most $b$ from all larger ones and determines every linear congruence needed there. Take a common multiple over the finitely many primes and branches. The empty support and the few inputs below 5 are immediate; for an exact singleton support, a prescribed finite exception $p^a$ can be detected by its valuation modulo $p^{a+1}$.

It follows that, on $n=\prod_{p\in P}p^{a_p}$ with $a_p\ge1$, the solution vectors form a finite union of Cartesian products of singletons and arithmetic rays. Indeed each sequence $p^a\bmod M$ is eventually periodic, including at nonunits. Enumerate residue tuples with passing product and take the coordinatewise inverse images. An infinite set of solutions would contain a whole family $n_0p^{jd}$, $j\ge0$, with $p\in P$ and $d>0$. At the moving prime some branch must have $U=V=0$: equivalently, the interpolating branch and its derivative vanish at the specified rational point $x_0$.

The modulus is an existence result. Its proof gives no algorithm for deciding whether the two $p$-adic constants are both zero. The earlier [explicit bounds for checked nonsingular primes](smooth-quartic-support.md) remain useful precisely because they do not need that decision.
