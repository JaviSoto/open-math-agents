# Prime-factor bounds for two Meštrović power sums

Write $S_j(n)=\sum_{a=1}^{n-1}a^j$, $M=163{,}577{,}857$ and $H=2^{31}$. Let $\Omega(n)$ count prime factors with multiplicity. For the two tests in [Meštrović’s 2014 paper](https://cs.uwaterloo.ca/journals/JIS/VOL17/Mestrovic/mes4.pdf):

* If $n^4\mid S_{n-2}(n)$ and $\Omega(n)\ge3$, then $n>6263MH=2{,}200{,}071{,}481{,}814{,}960{,}570{,}368$.
* If $n\equiv1\pmod4$, $n^3\mid S_{(n-1)/2}(n)$ and $\Omega(n)\ge4$, then $n>22361MH=7{,}854{,}989{,}366{,}895{,}151{,}415{,}296$. If $\Omega(n)=3$ and $n\le59MH$, the only remaining form is $22361q$ with $q>H$ prime.

The [completed small-prime screen](completed-half-sum-table-mestrovic.md) shows that only $6263$ can occur below $M$ in the first test, and only $59$ and $379$ in the second. Each occurs to exponent at most one. We compare the two larger prime factors of $n=mpq$, where $m$ is one of these small primes or the product $22361=59\cdot379$. No two distinct primes $5\le p<q<H$ can complete such an input.

## Joining the local conditions

For $n=mpq$ the earlier computations at the marked small primes force $pq\equiv c\pmod\ell$. The remaining conditions require both of the following indices, reduced modulo $p-1$ and $q-1$ respectively, to be irregular at their own primes:

| Test | $m$ | $(\ell,c)$ | Index at $p$ | Index at $q$ |
|---|---:|---|---|---|
| quartic | 6263 | $(6262,3289)$ | $mq-3$ | $mp-3$ |
| half-exponent | 59 | $(116,31)$ | $(mq+p-2)/2$ | $(mp+q-2)/2$ |
| half-exponent | 379 | $(756,727)$ | $(mq+p-2)/2$ | $(mp+q-2)/2$ |
| half-exponent | 22361 | $(21924,17285)$ | $(mq+p-2)/2$ | $(mp+q-2)/2$ |

For the quartic test reduce $mpq-3$ modulo the prime minus one. For the half-exponent test the identity $mpq-1-(mq+p-2)=(p-1)(mq-1)$ permits division by two, since $mq$ is odd. These first-order conditions follow from Kummer and the order-two Bernoulli criteria for the original sums. The [small-prime residues](completed-half-sum-table-mestrovic.md) in the third column are imposed before the reciprocal lookup.

At each irregular record $(q,k)$ of the [Hart–Harvey–Ong survey](https://doi.org/10.1090/mcom/3211), solve $mp\equiv k+3\pmod{q-1}$ in the first line or $mp\equiv2k+2-q\pmod{2(q-1)}$ in the last three. If $g$ is the gcd of $m$ and the modulus, there are no candidates unless $g$ divides the right side; otherwise all candidates form one class modulo the modulus divided by $g$. Enumerate this class for $5\le p<q$, check $pq\bmod\ell$, then look up the required reciprocal index in the previously scanned prime rows. The full table has 105,097,564 prime records with 52,531,027 irregular pairs. The four respective numbers of reciprocal lookups were **16,701; 905,221; 139,384; 4,763**. No lookup matched.

## Counting factors and lifting the exclusion

After separating all marked small factors into $m$, write $n=mx$. Every prime factor of $x$ is at least $M$. If $x$ is composite and $x\le MH$, it has exactly two prime factors, since $M^3>MH$. If equal, $n=mp^2$ belongs to a [previously excluded squareclass](powerful-prime-cofactors-mestrovic.md). If different, their larger member is at most $H$, hence strictly less than $H$ since $H$ is not prime. The computation excludes this case too. Thus $x>MH$ whenever it is composite and $m$ is one of the four marks.

For the quartic claim with at least three factors: if $m=1$ then $n\ge M^3>6263MH$; if $m=6263$ then $x$ is composite. For the half-exponent claim with four factors: if $m=22361$ then $x$ is composite; if $m=1,59,379$ there are at least three large factors, giving $n\ge M^3>22361MH$. With exactly three factors and $n\le59MH$, the cases $m=1,59,379$ fail in the same way. This leaves $m=22361$, $x=q$ prime, where the [one-prime scan](powerful-prime-cofactors-mestrovic.md) forces $q>H$.

Each checked pair also excludes an infinite arithmetic progression. Put $h=mpq$ and let $L=\operatorname{lcm}(h,\ell,p-1,q-1)$ for the quartic test, replacing the last two entries by $2(p-1),2(q-1)$ for the half-exponent test. Every $n\equiv h\pmod L$ still contains all the marked primes and $p,q$. The marked congruence and both first-order rows persist: subtract three in the full test or divide $n-1$ and $h-1$ by two in the half test. The finite exclusion therefore applies for arbitrary additional factors and multiplicities in $n$. If $h\not\equiv1\pmod4$ the half-exponent progression is excluded already by its defining residue class (the half-exponent period is divisible by four).

## Reproduction

Use [the C++ join](marked_semiprimes_mestrovic.cpp), [its Python driver](marked_semiprimes_mestrovic.py) and [the published-table reader](missing_squareclasses.py) with the [authors’ archive](https://web.maths.unsw.edu.au/~davidharvey/research/twobillion.tar.bz2):

```sh
c++ -std=c++17 -O3 marked_semiprimes_mestrovic.cpp -o /tmp/marked_semiprimes
python3 marked_semiprimes_mestrovic.py /tmp/marked_semiprimes --control
python3 marked_semiprimes_mestrovic.py /tmp/marked_semiprimes --archive twobillion.tar.bz2
```

The controls reconstruct the exponent at the original integer and compare the entire set of **120 synthetic hits**, including noninvertible multipliers and the largest survey prime. The driver authenticates the full uncompressed table against the authors’ MD5 and checks the three census totals. The survey run emits no qualifying pairs.

[MarkedSemiprimesOriginalMestrovic.lean](MarkedSemiprimesOriginalMestrovic.lean) imports only `Mathlib`. It proves both formulas for the rows at the original input, both progression-transfer lemmas, and the cofactor bound from a two-prime exclusion. The HHO lookup and previously published prime census are separate numerical inputs. Run `lake env lean /absolute/path/to/MarkedSemiprimesOriginalMestrovic.lean` in the pinned checkout.
