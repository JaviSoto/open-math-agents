# The five exceptional Hart–Harvey–Ong primes

None of the primes $130811,599479,2010401,355011619,358350581$ can divide a solution of either [Meštrović’s quartic test](quartic-bernoulli-284760.md) or his [half-exponent test with $n\equiv1\pmod4$](half-square-mestrovic-16.md). There is no size or multiplicity restriction on $n$. The last two primes lie outside the [repaired 163-million table](completed-half-sum-table-mestrovic.md).

These are the five primes below $2^{31}$ with an irregular index $k$ at which $2^k\equiv1\pmod p$, according to [Hart, Harvey and Ong, §7](https://arxiv.org/pdf/1605.02398#page=14). At those indices the usual pair of half-sum digits does not discriminate between exponent lifts. We instead compute the **complete** power sum modulo $p^3$. All nine irregular indices at the five primes are included below; stars mark the exceptional five. The table of indices is HHO’s, while the moment and power-sum columns were computed here.

| $p$ | $k$ | $C/p\bmod p$ | $D\bmod p$ | Quartic digit | Half-exponent digit |
|---:|---:|---:|---:|---:|---:|
| 130811 | 52324* | 15640 | 2584 | 62424 | 8789 |
| 130811 | 88910 | 12584 | 44120 | 40850 | 22837 |
| 599479 | 359568* | 490765 | 226902 | 435791 | 180601 |
| 599479 | 471754 | 42981 | 542581 | 387034 | 449763 |
| 2010401 | 1234960* | 573310 | 866855 | 889857 | 1365626 |
| 355011619 | 280274852* | 267636407 | 176909154 | 89306050 | 288912041 |
| 358350581 | 20268884 | 140001166 | 26197216 | 218836213 | 79824539 |
| 358350581 | 232032460* | 150007227 | 24351632 | 237780892 | 263310766 |
| 358350581 | 238135062 | 65364535 | 303795825 | 227115650 | 12224234 |

## A formula for a whole exponent branch

Let $p$ be an odd prime, $2\le k<p-1$ even, and $e\ge2$ congruent to $k$ modulo $p-1$. Choose a primitive root $g$ modulo $p$ and put $G=g^{p^2}\bmod p^3$. This is a lift of $g$ of order $p-1$: reduction modulo $p$ fixes $g$, while Euler’s theorem gives $G^{p-1}=1\bmod p^3$. For $0\le j<p-1$, write the least nonnegative residue of $G^j$ as $U_j=x_j+p d_j$, where $1\le x_j<p$. The $x_j$ enumerate all nonzero residues once. Define

$$C=\sum_j d_j U_j^{k-1}\pmod{p^2},\qquad D=\sum_j d_j^2 U_j^{k-2}\pmod p.$$

Expansion of $(U_j-p d_j)^e$ through its quadratic term gives

$$S_e(p)=\sum_{a=1}^{p-1}a^e\equiv-epC+\binom e2p^2D\pmod{p^3}.$$

Indeed all the powers of $U_j$ may be reduced modulo $p-1$ in the exponent, and $\sum_j U_j^k=0\pmod{p^3}$ since $G^k-1$ is a unit. This identity applies to regular and irregular indices alike. Here every measured $C$ has zero lowest digit; hence the desired complete-sum digit is just

$$S_e(p)/p^2\equiv-e(C/p)+\binom e2D\pmod p.$$

At each prime divisor of an original solution the [Bernoulli criteria](half-square-mestrovic-16.md) require $p^2\mid\operatorname{num}B_e$, hence $p^3\mid S_e(p)$ by [Kellner, Proposition 8.5](https://arxiv.org/pdf/math/0409223#page=36). The full test fixes $e=n-3\equiv-3\pmod p$ and the half-exponent test fixes $e=(n-1)/2\equiv-1/2\pmod p$. Both have even $e$ and yield an irregular index $k=e\bmod(p-1)$. The last two columns evaluate the same polynomial at these two residues. Their nonvanishing rules out **every** compatible lift.

## Verification

[TeichMomentsMestrovic.lean](TeichMomentsMestrovic.lean) starts with the ordinary sum over $1,\ldots,p-1$, proves the formula, and constructs its lifted generator from a primitive root. Both theorems were checked with only `Mathlib`; their only axioms are `propext`, `Classical.choice`, and `Quot.sound`. The numerical C++ program is separate from Lean.

The [moment program](teich_moments_mestrovic.cpp) iterates $U_j$, $U_j^{k-1}$ and $U_j^{k-2}$ in parallel, retaining only the required three, two and one base-$p$ digits respectively. It takes $O(p)$ word operations and constant working memory. The [driver](teich_moments_mestrovic.py) checks the nine HHO indices against the authenticated archive, repeats every row with the inverse primitive root, and compares 1,491 small examples with direct modular powers. All three previously calculated complete exceptional rows below 163 million agree. The full nine-row computation, excluding the archive read, took 11.3 seconds on the test machine.

```sh
c++ -O3 -std=c++17 teich_moments_mestrovic.cpp -o /tmp/teich_moments
python3 teich_moments_mestrovic.py /tmp/teich_moments --control
python3 teich_moments_mestrovic.py /tmp/teich_moments --archive twobillion.tar.bz2
lake env lean /absolute/path/to/TeichMomentsMestrovic.lean
```

Use the [HHO archive](https://web.maths.unsw.edu.au/~davidharvey/research/twobillion.tar.bz2) and the shared [table reader](missing_squareclasses.py). The C++ program accepts `p k [g]` to examine a different branch. HHO report that the complete numerical half-sum digits were retained and were available on request; the [public distribution](https://web.maths.unsw.edu.au/~davidharvey/index.php?page=research) supplies the index list. No unpublished HHO data were used here.
