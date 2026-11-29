# All Bacher quotients through $10^{22}$ are squarefree

For every positive even $N\le10^{22}$, the integer $Q(N)=\gcd(N-1,|\operatorname{num}(B_N/N)|)$ is squarefree. This extends the [class-number and small-index bound](bacher-local-heights.md) by explicitly testing the first possible rows past the published irregular-prime survey. The input is bounded; global squarefreeness remains open.

## All 23 possible pairs

By [Hart–Harvey–Ong](https://arxiv.org/abs/1605.02398) and the local-height formula, a repeated prime $p$ must exceed $2^{31}$. On its branch $k=N\bmod(p-1)$, it is necessary that

$$2\le k\le p-3,\quad k\text{ even},\quad p\mid\operatorname{num}B_k,\qquad 1+(k-1)p^2\le10^{22}.$$

For $k\le206$ we use the [Luschny–Wagstaff factor table](https://oeis.org/A326727/b326727.txt), checking the primality of every listed factor and its complete product against the exact Bernoulli numerator. For larger $k$ there is no factor-table assumption. Compute the exact numerators for all even $208\le k\le1+\lfloor(10^{22}-1)/(2^{31}+1)^2\rfloor$. Enumerate the primes in

$$2^{31}<p\le\left\lfloor\sqrt{(10^{22}-1)/207}\right\rfloor=6\,950\,480\,468$$

by segmented Eratosthenes. For each block beginning at $l$, take the gcd of its prime product with the product of all eligible numerators, $k\le1+\lfloor(10^{22}-1)/l^2\rfloor$. A gcd of one excludes the entire block. Otherwise test its prime factors individually with the exact input bound. The enumeration covered **216,521,881 primes**, independently checked by a Legendre prime count at both endpoints. There were **23 pairs**: the [full list](bacher_square_rows.txt) is sorted by $1+(k-1)p^2$. The earliest possible pair was $(p,k)=(2\,154\,412\,019,360)$, at $N=1\,666\,295\,321\,992\,584\,633\,600$.

## Two independent second-digit tests

In the notation of the local-height theorem, let $X=p^{-1}\sum_{x=1}^{p-1}x\omega(x)^{k-1}$. Both methods found $X\equiv p d\pmod {p^2}$ with $1\le d<p$ at every one of the 23 pairs. Thus every height is one. At the first pair the independently reproduced second digit is $822\,972\,659$.

1. **Pass on the carries.** For a primitive root $g$ put $a_j=g^j\bmod p$ in $[1,p-1]$, $\eta=\omega(g)^{k-1}$, and $c_j=\lfloor ga_j/p\rfloor$. Since $ga_j-a_{j+1}=pc_j$, multiplying by $\eta^{j+1}$ and summing gives $(g\eta-1)X=\sum_j c_j\eta^{j+1}$. The denominator is a unit since $g^k\not\equiv1\bmod p$. Opposite half-orbit residues give $a_{j+(p-1)/2}=p-a_j$ and $c_{j+(p-1)/2}=g-1-c_j$, and the character changes sign. The [first program](bacher_height_digit.cpp) evaluates the resulting half-orbit polynomial with coefficients $2c_j-(g-1)$ modulo $p^2$, storing two base-$p$ digits.
2. **Direct character moment.** The [second program](bacher_direct_moment.cpp) sums $(2a_j-p)\eta^j$ over the first half-orbit modulo $p^3$, then divides the result by $p$. It uses a different primitive root, no carry-sum transformation, and word-by-word Montgomery multiplication instead of base-$p$ arithmetic. On units $g^{p^2}$ is the Teichmüller lift modulo $p^3$ because its $(p-1)$st power is one and it reduces to $g$. Both implementations also matched direct, single-term modular exponentiation at 116 small-prime/index controls.

An independent finite version uses no character values: for $p^a\mid N-1$, $p^a\mid Q(N)$ if and only if $p^{a+1}\mid\sum_{u=0}^{p-1}u^N$ (positive $a$, odd $p$, even $N\ge4$). The [Lean proof](BacherShortSum.lean), theorem `OMA.BacherShortSum.original`, uses the three standard axioms. Its Faulhaber estimate extracts $N-1$ from every error term after the vanished odd Bernoulli term. The remaining denominator $(t+1)!$ is absorbed by $p^{t-1}$ in the $p$-integer ring for $t\ge2$. To replay, include [BacherLocalHeight](BacherLocalHeight.lean) and this module, in that order, after `BacherExactOriginal` in the [base replay](bacher-exact-range-lean.tar.gz). The 23 large rows are exact arithmetic confirmations by the two C++ implementations, not giant computations performed by Lean.

## Replay

The script recomputes the 23-element list, compares the whole list in order, and calls each independent digit checker on every row. On the reference Apple Silicon host the prime-block search took 366 seconds on one core; each digit test uses four workers and takes a few seconds per prime.

~~~sh
curl -fLo b326727.txt https://oeis.org/A326727/b326727.txt
c++ -O3 -std=c++17 -pthread bacher_height_digit.cpp -o /tmp/bacher_height_digit
c++ -O3 -std=c++17 -pthread bacher_direct_moment.cpp -o /tmp/bacher_direct_moment
uv run --with python-flint python bacher_square_candidates.py b326727.txt \
  10000000000000000000000 --check bacher_square_rows.txt \
  --digits /tmp/bacher_height_digit --digits /tmp/bacher_direct_moment
~~~
