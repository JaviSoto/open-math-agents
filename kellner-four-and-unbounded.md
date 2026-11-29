# How many irregular primes can one Bernoulli quotient contain?

For even $N\ge2$ put $A_N=\lvert\operatorname{num}(B_N/N)\rvert$. Bacher's numerator ratio is

$$Q(N)=\frac{\operatorname{num}(B_N/N)}{\operatorname{num}(B_N/(N(N-1)))}=\gcd(A_N,N-1).$$

The first $N$ for which $Q(N)$ has four distinct prime divisors is

$$\boxed{N=2{,}044{,}551{,}197{,}868,\qquad Q(N)=101\cdot353\cdot547\cdot2557=49{,}867{,}102{,}387.}$$

There is **no upper bound on the number of distinct prime divisors of $Q(N)$**, even if $N$ is restricted in advance to any arithmetic progression of positive even integers. For any prescribed rank, an entire subprogression attains at least that rank. These two statements have different proofs: the first is an exhaustive finite computation; the second does not use a table.

## Extending a progression

**Fresh prime lemma.** Let $\mathcal A$ be an infinite arithmetic progression of positive even indices, and $S$ a finite set of primes. There is some $E\in\mathcal A$ for which $A_E$ has a prime factor outside $S$.

Choose $E_0\in\mathcal A$. For $q\in S$ with $q-1\mid E_0$, restrict to $E\equiv E_0\bmod(q-1)$; by von Staudt–Clausen, $q$ cannot divide $A_E$. This includes $q=2$. For each remaining $q$, $\widehat B_{E_0}=B_{E_0}/E_0$ is $q$-integral and nonzero. Put $v=v_q(\widehat B_{E_0})$. The [Kummer congruence modulo $q^{v+1}$](https://arxiv.org/pdf/math/0409223#page=1) gives

$$(1-q^{E-1})\widehat B_E\equiv(1-q^{E_0-1})\widehat B_{E_0}\pmod{q^{v+1}}$$

on the subprogression $E\equiv E_0\bmod\varphi(q^{v+1})$. Both Euler factors are units; consequently $v_q(A_E)=v$. All of these restrictions contain $E_0$, so their intersection still contains an infinite arithmetic progression. The largest divisor of $A_E$ supported on $S$ is constant there. But Euler's formula $|B_E/E|=2(E-1)!\,\zeta(E)/(2\pi)^E$ tends to infinity, and $A_E\ge|B_E/E|$. This supplies the fresh prime.

**Extension theorem.** Fix $a,b\in\mathbb Z$, $a\ne0$, a lower bound $Y$ and an arithmetic progression $\mathcal A$ of positive even $N$. Given $h\ge1$, there are distinct primes $p_1,\ldots,p_h>Y$ and an infinite subprogression on which every $p_i$ divides $A_N$ and divides $aN+b$ **exactly once** (in the integer $aN+b$).

To add one prime, let $L$ be the positive common difference of the current progression. Apply the lemma excluding all primes up to $Y$, all divisors of $aL$, and all previously selected primes. Take $p\mid A_E$ outside this set. In particular $p-1\nmid E$, and on $N\equiv E\bmod(p-1)$ the first Kummer congruence gives $p\mid A_N$. Now impose

$$N\equiv E\bmod\operatorname{lcm}(L,p-1),\qquad aN+b\equiv p\bmod p^2.$$

The second equation determines a residue modulo $p^2$ because $p\nmid a$. The two moduli are coprime, so CRT gives the new subprogression, preserving every previous divisibility. Iteration proves the claim. For $a=1,b=-1$ this proves the assertion about $Q$. In [Kellner's terminology, Definition 4.4](https://arxiv.org/pdf/math/0410297#page=8), every finite set of strong friendly irregular pairs can therefore be enlarged by a new pair with arbitrarily large prime: start with its solution progression from Theorem 4.5. In particular, every one of his minima $M_h$ is finite.

One can use different linear forms at successive steps. For example write $n=4t+3$ and consider [Meštrović's two cubic sums](https://cs.uwaterloo.ca/journals/JIS/VOL17/Mestrovic/mes4.pdf) with exponents $n-2$ and $(n-1)/2$. For the first use even Bernoulli index $E=4t$, $n=E+3$; for the second use $E=2t$, $n=2E+3$. Apply the extension to the current progression of $E$, then pull its subprogression back to $t$. Alternating the two choices gives, on one progression of $n$, arbitrarily many distinct primes $p\parallel n$ satisfying $p\mid\operatorname{num}(B_{n-3})$, and another arbitrarily large, disjoint set satisfying $p\mid\operatorname{num}(B_{(n-3)/2})$. These are local cubic successes. Indeed for $p>3$, odd $e=n-2$ or $(n-1)/2$ and $p\parallel n$, the leading nonzero term in Faulhaber's expansion of $\sum_{i=1}^{n-1} i^e$ is $(e/2)n^2B_{e-1}$. The cubic term vanishes for $e\ge5$ and terms of degree $j\ge4$ have valuation at least $j-v_p(j)-1\ge3$. Thus each selected prime cube divides its corresponding original sum. This does not give the full modulus $n^3$ or require the same primes to work in both sums.

## The first index of rank four

[Kellner, Algorithm 4.6](https://arxiv.org/pdf/math/0410297#page=10) gives $M_2=107{,}430$ and $M_3=3{,}754{,}314{,}782$. [Tony Noe's note in OEIS A090496](https://oeis.org/A090496) already explains why composite quotients spoil Bacher's proposed prime-value progressions. We use Kellner's even index $N$, twice the input to the OEIS numerator ratio.

Write $d=N-1$. A prime $p\mid d$ divides the quotient exactly when $(p,k)$ is an irregular pair with $N\equiv k\bmod(p-1)$. Equivalently $d\equiv p(k-1)\bmod p(p-1)$. A starting upper bound $U=5{,}642{,}288{,}296{,}782$ comes from the four primes $103,401,409,587$. For $d<U$ order four contributing primes and call them $p<q<r<s$. Then $p^4<U$, $pq^3<U$, $pqr^2<U$, and $s\le38{,}576{,}847$ because the three smallest irregular primes are $37,59,67$.

The first computation enumerated irregular pairs at $p,q,r$ in these ranges, intersected the three congruences by generalized CRT, and factored $d/(pqr)$ at every surviving $d$. Each possible fourth prime factor was tested against the [Buhler–Harvey indices](https://people.reed.edu/~jpb/bernoulli/). There are no duplicate records or gaps in the part needed here; the program checks the ordering and authenticates the entire source. Reducing the upper bound on finding a witness left 4,806 cofactors to factor. The same program first reproduced the published $M_2,M_3$.

A second computation fixed the resulting bound and used the independently published [Hart–Harvey–Ong table](https://doi.org/10.1090/mcom/3211). It selected **two** irregular pairs, not three, and wrote $d=pqh$. It solved $qh\equiv k-1\bmod(p-1)$ and $ph\equiv l-1\bmod(q-1)$ directly for $h$. It factored every resulting $h>q^2$ and tested each factor $s>q$ against the table: **5,302,359** factorizations, exactly one success. No fourth prime larger than $13{,}978{,}785$ is possible at this bound.

At that index, $N-1=41\cdot101\cdot353\cdot547\cdot2557$ is squarefree and $41$ is regular. The four irregular pairs, in order, are $(101,68),(353,300),(547,270),(2557,1464)$. The driver also verifies them by direct power sums modulo $p^2$ at the small indices: for even $2\le k<p-1$, $\sum_{i=1}^{p-1}i^k\equiv pB_k\bmod p^2$ by Faulhaber. This checks the value of the quotient without constructing the enormous Bernoulli numerator.

## Reproduce

Download [To163.gz](https://people.reed.edu/~jpb/bernoulli/To163.gz) and [twobillion.tar.bz2](https://web.maths.unsw.edu.au/~davidharvey/research/twobillion.tar.bz2). Use [the Python search](kellner_four_minimum.py), [the independent C++ check](kellner_four_check.cpp), and [the authenticated HHO reader](missing_squareclasses.py).

~~~sh
python3 kellner_four_minimum.py search To163.gz
c++ -O3 -std=c++17 -Wall -Wextra kellner_four_check.cpp -o /tmp/kellner_four_check
python3 kellner_four_minimum.py independent twobillion.tar.bz2 /tmp/kellner_four_check
~~~

The full uncompressed BH table and the HHO index member are checked against MD5 `a9b0eb7c97a5e9d2163936ea145d70a6` and `1058f8add5f70c71d578c7cd87e00a7e`, respectively. The lower bound is a finite computation with published irregular-pair data. Neither this minimum nor the progression theorem uses the conjectural global Morishima bound.
