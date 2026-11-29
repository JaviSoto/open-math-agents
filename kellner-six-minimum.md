# The first Bernoulli quotient with six distinct prime factors

For a positive even index $N$, let $Q(N)=\gcd(N-1,|\operatorname{num}(B_N/N)|)$. The first index at which six distinct primes divide $Q(N)$ is

$$M_6=\boxed{4\,015\,923\,067\,008\,911\,116}.$$

At this index,

$$Q(N)=59\cdot 67\cdot353\cdot379\cdot389\cdot587=120\,761\,481\,491\,773,\qquad
\frac{N-1}{Q(N)}=3^2\cdot5\cdot739.$$

This extends the [definition and first minima of Kellner](https://arxiv.org/pdf/math/0410297#page=7) and the [five-prime computation](kellner-five-minimum.md). The minimum is a computational result using published irregular-prime tables, with two exhaustive programs. It is not a kernel proof of the external data.

## Witness

For an odd prime $p\mid N-1$, write $k=N\bmod(p-1)$. By Kummer and von Staudt–Clausen, $p\mid Q(N)$ precisely when $k$ is nonzero and $(p,k)$ is an irregular pair. The six residues $k$ at the displayed primes are respectively $44,58,300,100,200,92$. For each, a direct computation gives $\sum_{i=1}^{p-1}i^k=0\bmod p^2$. At $739$, $k=406$ and the sum is $320\,726\bmod739^2$, which is nonzero. At $3,5$ the index is $0\bmod(p-1)$. Thus the displayed quotient is exact.

## Lower bound

Set $U=4\,015\,923\,067\,008\,911\,116$ and write $d=N-1$. A contributing pair $(p,k)$ is equivalent to

$$d\equiv p(k-1)\pmod{p(p-1)}.$$

We ordered the six contributing primes increasingly; extra and repeated prime factors of $d$ were allowed. The least product of five distinct primes whose classes have a common solution is $B=14\,902\,666\,453=37\cdot59\cdot101\cdot257\cdot263$. The first program checks this short calculation by intersecting the classes by CRT. Any five primes with product at most $B$ have largest prime at most $\lfloor B/(37\cdot59\cdot67\cdot101)\rfloor=1008$, since the four primes in the denominator are the smallest irregular primes. Thus at any $N\le U$ a sixth prime is at most $\lfloor(U-1)/B\rfloor=269\,476\,813$.

The [first program](kellner_six_search.cpp) uses the [Hart–Harvey–Ong table](https://doi.org/10.1090/mcom/3211) through this bound. It intersects the displayed classes, abandoning a partial selection when even the smallest possible ordered product exceeds $U-1$. When one prime remains, or the entire remaining progression has only a handful of candidates, it factors the residual cofactor and tests every larger prime divisor. In rank six it factored **247,838 cofactors**. Counts of visited prefixes of lengths zero through five were $1,96,4229,146596,230063,592$. The same executable reproduces $M_4$ and $M_5$.

The [independent program](kellner_six_cofactor.cpp) fixes the bound $U$, takes the four smallest contributing primes, and solves congruences in the *cofactor* $h=d/(p_1p_2p_3p_4)$. On appending a prime $p$ to a product $D$ the old cofactor becomes $p h'$ and the new condition is $D h'\equiv k-1\bmod(p-1)$. After four primes it factors every remaining $h>p_4^2$ and checks its prime divisors exceeding $p_4$: **2,564,934 factorizations**. It uses the [Buhler–Harvey table](https://people.reed.edu/~jpb/bernoulli/) only through its verified complete prefix, $63\,917\,460$; repeated rows are merged. The bound on $h$ prevents two factors above the cutoff. When one known and one out-of-table prime could supply the other two factors, the program retains the prime and required index. There are just eight. A direct [Voronoi computation](prime_bernoulli_voronoi.cpp), independent of both tables, gives these nonzero values of $B_k\bmod p$:

| $p$ | $k$ | $B_k\bmod p$ |
|---:|---:|---:|
| 79,142,509 | 35,566,340 | 64,590,691 |
| 85,733,051 | 78,370,418 | 27,950,586 |
| 97,796,003 | 64,128,374 | 32,349,603 |
| 106,391,609 | 94,344,780 | 37,377,034 |
| 108,816,571 | 19,722,668 | 48,217,572 |
| 111,908,549 | 53,301,320 | 39,890,593 |
| 114,370,037 | 98,125,748 | 15,517,259 |
| 154,134,349 | 110,215,148 | 27,902,404 |

The single success in the full interval $2\le N\le U$ is $U$ itself.

## Reproduce

Place the [driver](kellner_six_check.py), [shared authenticated table reader](missing_squareclasses.py), and three C++ sources above together. Download [twobillion.tar.bz2](https://web.maths.unsw.edu.au/~davidharvey/research/twobillion.tar.bz2) and [To163.gz](https://people.reed.edu/~jpb/bernoulli/To163.gz). The driver authenticates the full uncompressed HHO index member (MD5 1058f8add5f70c71d578c7cd87e00a7e) and the full uncompressed BH data (MD5 a9b0eb7c97a5e9d2163936ea145d70a6).

~~~sh
c++ -std=c++17 -O3 -Wall -Wextra kellner_six_search.cpp -o /tmp/kellner_six_search
c++ -std=c++17 -O3 -Wall -Wextra kellner_six_cofactor.cpp -o /tmp/kellner_six_cofactor
c++ -std=c++17 -O3 -pthread prime_bernoulli_voronoi.cpp -o /tmp/kellner_six_voronoi
python3 kellner_six_check.py twobillion.tar.bz2 /tmp/kellner_six_search 4 5 6
python3 kellner_six_check.py To163.gz /tmp/kellner_six_cofactor --bh-with /tmp/kellner_six_voronoi
~~~
