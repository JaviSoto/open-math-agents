# No repeated small prime in the cubic half-exponent congruence

Suppose $n\equiv3\pmod4$ and $n^3$ divides $\sum_{i=1}^{n-1}i^{(n-1)/2}$. Then **every prime $p<63,917,461$ dividing $n$ occurs just once**. In particular, this applies to non-Korselt primes as well: there is no condition $p-1\mid n-1$. The size of $n$ and its other factors are unrestricted.

This is the congruence in [Meštrović’s Conjecture 15](https://cs.uwaterloo.ca/journals/JIS/VOL17/Mestrovic/mes4.pdf). It shares a prime-local test with [the cubic full-exponent congruence](cubic-multiplicities-284759.md), but has a different forced exponent. That difference removes even the exceptional repeated-prime row at $6263$.

## Proof

Put $e=(n-3)/2$. The cubic half-exponent criterion gives $n\mid\operatorname{num}B_e$. The inputs $n=3,7$ are not solutions. For the others $e\ge4$ is even. For every $p\mid n$, von Staudt–Clausen gives $p-1\nmid e$; in particular $3\nmid n$. Also $n$ is odd. For $p\ge5$, the relation $2e+3=n$ gives $p\nmid e(e+1)$. The branch $e\equiv2\pmod{p-1}$ is excluded by the first-order Kummer congruence and $B_2=1/6$. This excludes $p=5$ as well.

If $p^2\mid n$, then $p^2\mid\operatorname{num}B_e$. Since neither $B_e$ nor $B_{e-2}$ has a denominator divisible by $p$, the even Faulhaber expansion now forces $S_e(p)\equiv0\pmod{p^3}$. Comparing the two pairings $j,p-j$ and $2j,p-2j$ of the nonzero residues gives a second necessary condition $\sum_{j=1}^{(p-1)/2}j^{e-1}\equiv0\pmod{p^2}$. These local implications, starting from the original sum, are [checked in Lean](HalfCubicMultiplicityOriginal.lean). Compare [Kellner, Proposition 8.5](https://arxiv.org/pdf/math/0409223#page=36) on the even-power-sum criterion.

Let $k=e\bmod(p-1)$, so $(p,k)$ must be an irregular pair, and write $e=k+(p-1)y$. The relation $2e+3=n$ gives $2y\equiv 2k+3\pmod p$. Expanding $j^{p-1}=1+p q_j$ in the half sum, the auxiliary residues $s,t$ in [Buhler and Harvey’s table](https://people.reed.edu/~jpb/bernoulli/) must satisfy

$$2s+(2k+3)(t-s)\equiv0\pmod p.$$

We checked the authors’ published checksum and all 4,578,239 irregular-pair records. The [coverage audit](irregular_rows_284760.py) counts repeated entries separately: $63,917,461$ is the first missing odd prime. Only the three rows below survive the half-sum check anywhere in the file. Each has $s=t=0$.

Repeated divisibility implies $2e+3\equiv0\pmod{p^2}$, fixing $y$ modulo $p^2$. Choose $0\le y_0<p^2$ satisfying $2(1-p)y_0\equiv 2k+3\pmod{p^2}$ and put $u=k+(p-1)y_0$. Then $u\equiv e\pmod{\varphi(p^3)}$. Euler’s theorem gives $S_e(p)\equiv S_u(p)\pmod{p^3}$. All three complete sums fail the required divisibility:

| $p$ | $k$ | $u$ | $S_u(p)/p^2\pmod p$ |
|---:|---:|---:|---:|
| 130,811 | 52,324 | 895,368,720,510,184 | 28,305 |
| 599,479 | 359,568 | 129,220,314,750,504,648 | 412,240 |
| 2,010,401 | 1,234,960 | 4,991,358,937,370,274,160 | 223,617 |

The [integer-arithmetic check](cubic_half_repeated_15.py) verifies each residue directly; run `python3 cubic_half_repeated_15.py To163.gz`. The historical record coverage and these three finite computations are external to the Lean proof, which establishes the local conditions for arbitrary $p\ge7$, without assuming the table.
