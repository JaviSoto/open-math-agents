# The first five-prime Bernoulli quotient

The least positive even $N$ for which $Q(N)=\gcd(N-1,|\operatorname{num}(B_N/N)|)$ has at least five distinct prime factors is

$$\boxed{733\,869\,514\,261\,368}.$$

Here $N-1=11\cdot17\cdot59\cdot101\cdot491\cdot673\cdot1993$ and

$$Q(N)=59\cdot101\cdot491\cdot673\cdot1993=3\,924\,435\,905\,141.$$

The regular primes $11,17$ do not contribute. The five irregular indices $N\bmod(p-1)$ at the remaining primes are respectively $44,68,338,408,912$. We verified each directly by summing $i^k$ modulo $p^2$. This is $M_5$ in [Kellner’s definition on pp. 7–8](https://arxiv.org/pdf/math/0410297#page=7), following the [four-prime minimum](kellner-four-and-unbounded.md).

## Proof of the minimum

Write $d=N-1$. For an irregular pair $(p,k)$ the exact conditions are $p\mid d$ and $d+1\equiv k\bmod(p-1)$, by Kummer's congruence. Equivalently,

$$d\equiv p(k-1)\pmod{p(p-1)}.$$

The five primes $59,131,311,557,617$ first gave a verified upper bound $U=835\,170\,625\,766\,122$. For any $N\le U$, order five contributing primes. The first four primes in the entire irregular-prime list are $37,59,67,101$, so the fifth selected prime is at most $\lfloor (U-1)/(37\cdot59\cdot67\cdot101)\rfloor=56\,536\,028$. This is below the first gap in the [Buhler–Harvey table](https://people.reed.edu/~jpb/bernoulli/).

The first search selected four irregular primes in increasing order, intersecting their classes by generalized CRT. With $j$ primes already selected, a candidate next prime $p$ need only be tried while their product times $p^{5-j}$ is below the current best $N$. At each resulting four-prime class $d$, we factored the remaining cofactor $d/(p_1p_2p_3p_4)$ and tested its prime factors above $p_4$ for their own irregular indices. The search factored **489** such cofactors, updating the upper bound when it found the minimum.

An independent search used [Hart–Harvey–Ong’s table](https://arxiv.org/abs/1605.02398), fixed the original upper bound, and selected only the first **three** primes $p<q<r$. Writing $d=pqrh$, the local conditions are $qrh\equiv k_p-1\bmod(p-1)$ and the corresponding congruences at $q,r$. Solving these directly in $h$ and factoring every surviving $h>r^2$ required **1,386,459** factorizations. Only two inputs succeeded anywhere up to $U$: the minimum and $U$ itself. Both algorithms allow extra factors, prime powers, and more than five qualifying primes.

Both complete input data files were authenticated: the uncompressed Buhler–Harvey data have MD5 a9b0eb7c97a5e9d2163936ea145d70a6; the Hart–Harvey–Ong index file has the authors' MD5 1058f8add5f70c71d578c7cd87e00a7e. This is an exhaustive finite computation, not a Lean formalization of the full tables.

## Reproduce

Put the [Python search](kellner_five_minimum.py), [shared arithmetic helpers](kellner_four_minimum.py), [C++ check](kellner_five_check.cpp), and [HHO checksum reader](missing_squareclasses.py) together. Use [To163.gz](https://people.reed.edu/~jpb/bernoulli/To163.gz) and [twobillion.tar.bz2](https://web.maths.unsw.edu.au/~davidharvey/research/twobillion.tar.bz2).

~~~sh
python3 kellner_five_minimum.py To163.gz
c++ -O3 -std=c++17 -Wall -Wextra kellner_five_check.cpp -o /tmp/kellner_five_check
python3 kellner_five_minimum.py --independent twobillion.tar.bz2 /tmp/kellner_five_check
~~~
