# A finite number of possible exponents on any fixed prime support below two billion

Fix a set $P$ of $r$ primes below $2^{31}$. At most $10^r$ positive integers with **exactly** this set of prime divisors satisfy Meštrović’s quartic congruence (Conjecture 13). Independently, the same bound holds for his cubic congruence on the half exponent with $n\equiv1\pmod4$ (Conjecture 16). No limit on $n$ or on its prime exponents is imposed. The more precise bound is $\prod_{p\in P}(1+i_p)$, where $i_p$ is the number of irregular indices at $p$. For support *contained in* $P$, use $\prod_{p\in P}(2+i_p)$ instead. These are cardinality bounds; they do not list the possible exponents.

The [earlier multiplicity argument](korselt-power-sum-descent.md) established this under a nonsingularity hypothesis. Here that hypothesis is removed throughout the full [Hart–Harvey–Ong range](https://arxiv.org/pdf/1605.02398#page=13). The computation uses the published facts about their half-sums and independently evaluates the five exceptional rows; it does not assume a conjecture about zeros of $p$-adic zeta functions.

## Checking nonsingularity

Write $\widehat B_j=B_j/j$. For any irregular pair $(p,k)$ put
$$\Delta(p,k)=(\widehat B_{k+p-1}-\widehat B_k)/p\pmod p.$$
These are rational congruences with denominators prime to $p$ after the indicated cancellation. Every irregular index satisfies $4\le k<p-1$; the index $2$ is regular. Neither $k$ nor $k+p-1$ is divisible by $p$.

Let $H_{j-1}=\sum_{a=1}^{(p-1)/2}a^{j-1}$. The Bernoulli-polynomial formula at $(p+1)/2$ gives
$$H_{j-1}\equiv (2^{1-j}-2)\widehat B_j\pmod{p^2},\qquad j=k,k+p-1.$$
Indeed the term of degree one in $p/2$ contains $B_{j-1}(1/2)=0$. The degree-two term has a denominator prime to $p$ since $p-1\nmid j-2$, and higher terms contribute zero modulo $p^2$ by von Staudt–Clausen. The constant multiplier is unchanged modulo $p$ when $j$ is shifted by $p-1$; both divided Bernoulli numbers vanish modulo $p$. Thus the published half-row values $s=H_{k-1}/p$ and $t=H_{k+p-2}/p$ satisfy
$$t-s\equiv(2^{1-k}-2)\Delta(p,k)\pmod p.$$

Hart, Harvey and Ong, §7, verified $s\ne t$ for every irregular pair below $2^{31}$ except possibly five; they treated those five with other cyclotomic tests. To make the needed assertion explicit, the following are the actual divided-Bernoulli differences for those five:

| $p$ | $k$ | $\Delta(p,k)\pmod p$ |
|---:|---:|---:|
| 130,811 | 52,324 | 129,519 |
| 599,479 | 359,568 | 486,028 |
| 2,010,401 | 1,234,960 | 571,773 |
| 355,011,619 | 280,274,852 | 266,557,042 |
| 358,350,581 | 232,032,460 | 346,174,765 |

## Reproducing the five values

Use the [integer verifier](bernoulli_branch_delta.cpp):

```sh
c++ -std=c++17 -O3 bernoulli_branch_delta.cpp -o branch_delta
./branch_delta 355011619 280274852 4
```

The last argument is the number of workers. The verifier finds a primitive root $g$ modulo $p$. Write $g x=r+p c$ with $1\le r<p$, for each $1\le x<p$, and $Q(r)=(r^{p-1}-1)/p\pmod p$. The second-order binomial expansion of $(r+pc)^j$ and the permutation of the nonzero residues give

$$ (g^j-1)\widehat B_j\equiv \sum_x c r^{j-1}+p\frac{j-1}{2}\sum_x c^2r^{j-2}\pmod{p^2}.$$

Here the ordinary even-power sum divided by $p$ agrees with $B_j$ modulo $p^2$ because $p-1\nmid j-2$. Subtract the formulas at $j=k+p-1$ and $j=k$ and divide by $p$. The increment of $g^j$ contributes zero modulo $p$ because $p\mid\widehat B_{k+p-1}$. This leaves

$$ 2(g^k-1)\Delta(p,k)\equiv
2\sum_x c r^{k-1}Q(r)-\sum_x c^2r^{k-2}\pmod p.$$

Along successive residues $x=g^h\bmod p$, all reduced powers advance geometrically, and $Q(r)\equiv Q(g)+Q(x)+c/r\pmod p$. The computation therefore takes a single pass with no exponentiation inside the main loop. The code also checks that the first-order carry sum vanishes, so it rejects regular indices. As an independent control, for all 220 irregular pairs below $3000$ the result agreed with direct modular summation of both powers modulo $p^3$ and subsequent division.

## The support bound

For each of the two conjectures the original congruence implies $n^2\mid\operatorname{num}B_e$ with $e=n-3$ or $e=(n-1)/2$, respectively. Each prime factor lies on a nonzero irregular branch and $p\nmid e$. On such a branch the [isometry of Kellner, Theorem 4.10](https://arxiv.org/pdf/math/0409223#page=16), gives valuation exactly $1+v_p(e-e')$ for the difference of the two interpolated values $(1-p^{e-1})B_e/e$ and $(1-p^{e'-1})B_{e'}/e'$. The branch parameter divides $e-e'$ by $p-1$, which is a unit.

Suppose two distinct multiplicities $2\le a<b$ occur on the same branch for solutions $n,n'$. Then $v_p(e-e')=v_p(n-n')=a$. Both interpolated values are divisible by $p^{2a}$, but their difference has valuation $1+a<2a$. Hence there is at most one multiplicity above one for each irregular branch. There are at most $i_p+1$ options for a prime in the exact support. Hart–Harvey–Ong found $i_p\le9$ throughout their range. Taking the product proves the claim.
