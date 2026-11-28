# How often a small prime can divide a cubic power-sum solution

Let $n>1$ satisfy Meštrović’s cubic congruence $n^3\mid S_{n-2}(n)$, where $S_e(n)=\sum_{i=1}^{n-1}i^e$. Every prime divisor $p<63,917,461$ occurs to the **first power only**, with one possible exception: $6263$ may occur to the second power, and never to the third. There is no upper bound on $n$ and no restriction on its other prime factors. This does not assert that a solution divisible by $6263^2$ exists.

The congruence is [Conjecture 12 in Meštrović’s paper](https://cs.uwaterloo.ca/journals/JIS/VOL17/Mestrovic/mes4.pdf); its proposed characterization of the solutions as primes [has a composite counterexample](https://github.com/lefttosolve2/open-math-agents/pull/30424).

## Why a repeated factor must pass the quartic tests

Every solution is odd and satisfies $n\mid\operatorname{num}B_{n-3}$. Thus if $p^2\mid n$, then $p^2\mid\operatorname{num}B_e$ for $e=n-3$. This is the same *local*, order-two condition imposed at every prime factor by the quartic problem. It does not assume quartic divisibility at $n$.

The small cases $p=2,3,5$ are excluded already for cubic solutions: parity excludes $2$; the zero Bernoulli branch excludes $3$; modulo $4$ the only even branches at $5$ are $0$ and $2$, the latter excluded since $p\nmid e$ and $B_2=1/6$. For $p\ge7$, the second-order condition implies the two tests

$$
p^3\mid S_e(p),\qquad
p^2\mid\sum_{j=1}^{(p-1)/2} j^{e-1}.
$$

Indeed $p-1\nmid e$ by von Staudt–Clausen. The even-power criterion and doubling the residue representatives exclude $p-1\mid e-2$. Consequently the even-index Faulhaber expansion for $S_e(p)/p^3$ differs from $B_e/p^2$ by a $p$-integral rational number. Pairing $j$ with $p-j$ and $2j$ with $p-2j$ in the now-vanishing complete sum yields the second test. [Kellner, Proposition 8.5](https://arxiv.org/pdf/math/0409223#page=36), gives the underlying even-power criterion; the two stated local implications are also checked in Lean.

## Table coverage and the exceptional exponent

Set $k=e\bmod(p-1)$ and write $e=k+(p-1)y$. Because $p\mid n$, $y\equiv k+3\pmod p$. The half sum divided by $p$ is affine in $y$ modulo $p$, by expanding $j^{p-1}=1+p q_j$. For the two auxiliary residues $s,t$ in the [Buhler–Harvey table](https://people.reed.edu/~jpb/bernoulli/), the necessary condition is $s+(k+3)(t-s)\equiv0\pmod p$.

We repeated the [table audit](irregular_rows_284760.py) on all 4,578,239 listed pairs, verifying the authors’ checksum. The first missing prime is $63,917,461$; 64,200 repeated records make the largest printed prime an invalid coverage bound. Only four rows survive the affine test:

| $p$ | $k$ | $S_{k+(p-1)(k+3)}(p)/p^2\pmod p$ |
|---:|---:|---:|
| 6,263 | 3,286 | 0 |
| 130,811 | 52,324 | 62,424 |
| 599,479 | 359,568 | 435,791 |
| 2,010,401 | 1,234,960 | 889,857 |

In every row the complete sum has the same value after increasing the exponent by $p(p-1)$. All further shifts are affine modulo $p^3$ because $j^{p(p-1)}\equiv1\pmod{p^2}$ for $p\nmid j$. The [complete-row calculation](third_order_rows_284760.py) therefore leaves only the first row.

Suppose now $6263^3\mid n$. Write $p=6263$. Then $p^3\mid\operatorname{num}B_e$ and $e\equiv-3\pmod{p^2}$. In the surviving branch $e\equiv3286\pmod{6262}$, so $e\equiv u=129011580838\pmod{\varphi(p^3)}$. Kummer transfer implies $p^3\mid\operatorname{num}B_u$. By the even-power-sum criterion at modulus $p^3$ this would force $p^6\mid S_u(p^3)$. Our direct kernel calculation instead finds

$$
 S_u(p^3)\equiv 6027p^5\pmod{p^6}.
$$

The check does not iterate through $p^3$ positions. Write each residue as $pj+i$, $0\le i<p$, $0\le j<p^2$, expand through degree five in $pj$ and sum each power of $j$ by Faulhaber’s identity. Terms of higher degree vanish modulo $p^6$. The resulting weighted sum has only $6263$ positions, each verified by modular exponentiation. Its nonzero digit agrees with the independent corrected Bernoulli digit $6\cdot6027\equiv4847\pmod p$ in the earlier quartic calculation.

## Reproduction

The [standalone proof](CubicMultiplicityOriginal284759.lean) imports only Mathlib. From the pinned project run `lake env lean /absolute/path/to/CubicMultiplicityOriginal284759.lean`. It checks the local tests for every repeated prime $p\ge7$ and the direct exceptional-row certificate at $6263$, including the original cubic condition. The cutoff $63,917,461$ and identification of the single surviving row additionally use the cited external data and the two Python checks; the multi-million-row historical table is not an assumption in any Lean theorem.
