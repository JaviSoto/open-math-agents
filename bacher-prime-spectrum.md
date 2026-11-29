# All exact prime values of Bacher's quotient below $2^{31}$

Among the 41,346,444 irregular primes below $2^{31}$, **41,346,318 occur as exact values of $Q(N)$ and 126 never occur**. All 126 exceptions, with their indices in [A092291](https://oeis.org/A092291) and their obstructing congruences, are in [this table](bacher-prime-spectrum-table.txt). Every regular prime is excluded by Kummer's congruence. This classifies primes in the indicated range; the input $N$ is **unbounded**.

Here $N$ is positive and even and $Q(N)=\gcd(N-1,|\operatorname{num}(B_N/N)|)$. The [first missing prime](first-undefined-a092291.md) is $2\,096\,569$. This computation uses the [Hart–Harvey–Ong survey](https://doi.org/10.1090/mcom/3211) for the complete irregular-index rows. It does not recompute their survey.

## The two certificates

For an irregular pair $(p,k)$, set $g=\gcd(k-1,p-1)$, $a=(k-1)/g$, and $M=(p-1)/g$. Search $x=a+jM$ for a certificate of occurrence. For **each irregular prime $q\mid g$**, require

$$\gcd(x,q-1)=1,\qquad
 (1+pgx)\bmod(q-1)\ \text{is not an irregular index at }q.$$

If this holds, choose arbitrarily large primes $s\equiv x\bmod\operatorname{lcm}(M,\{q-1:q\mid g,\ q\text{ irregular}\})$. The residue is reduced because $\gcd(a,M)=1$ and the additional coprimalities were tested. At $N=1+pgs$, $p\parallel N-1$ and $N\equiv k\bmod(p-1)$. Every irregular prime in $g$ has been excluded by its index, and regular primes never qualify. At $s$ the index is $1+pg\bmod(s-1)$. For $s$ larger than this fixed even index plus one and its nonzero Bernoulli numerator, $s$ is excluded by Kummer. Therefore **$Q(N)=p$**. This gives infinitely many inputs for each positive answer. In this computation it was enough to try $0\le j\le4$.

Conversely a pair $(p,k)$ can never give $Q(N)=p$ if another irregular prime $q$ satisfies

$$q(q-1)\mid p-1,\qquad q\mid k-1,\qquad k\bmod(q-1)\text{ is irregular at }q.$$

Indeed, $p\mid Q(N)$ on the branch forces $N\equiv k\bmod(p-1)$, so also $q\mid N-1$ and $q\mid Q(N)$. If every irregular index at $p$ has such an obstruction, $p$ is missing. The two tests need not cover every prime in general. For the full published range they covered every prime, without an unresolved case. Each missing prime had just **one** irregular index. The smaller primes responsible were:

| Obstructing prime $q$ | Number of missing primes |
|---:|---:|
| 37 | 104 |
| 59 | 10 |
| 67 | 8 |
| 101 | 1 |
| 103 | 2 |
| 307 | 1 |

## Reproduce

Compile the [one-pass classifier](bacher_prime_spectrum.cpp), then use the [authenticated reader](bacher_prime_spectrum.py) with [the authors' archive](https://web.maths.unsw.edu.au/~davidharvey/research/twobillion.tar.bz2) and the [shared digest verifier](missing_squareclasses.py). The program derives the certificates from the data and prints every case for which neither test succeeded. A [separate verifier](bacher_blockers.py) independently recomputes the index of each missing prime, checks that its full row is covered, and verifies the smaller-prime implication directly against the authenticated source.

~~~sh
c++ -O3 -std=c++17 -Wall -Wextra bacher_prime_spectrum.cpp -o /tmp/bacher_prime_spectrum
python3 bacher_prime_spectrum.py twobillion.tar.bz2 /tmp/bacher_prime_spectrum --report result.txt
python3 bacher_blockers.py result.txt twobillion.tar.bz2
~~~

The last line of the first run reads: `last 2147483647; irregular 41346444; attained 41346318; missing 126; unresolved 0; max-j 4`. The independently verified [first missing prime](first-undefined-a092291.md) also has a from-scratch, table-free check of its complete irregular row and explicit point witnesses for all 61,390 preceding irregular primes.
