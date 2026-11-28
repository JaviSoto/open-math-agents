# Which Carmichael numbers can pass the cubic power-sum test?

Write $S_e(n)=\sum_{i=1}^{n-1} i^e$. A Carmichael number $n$ satisfies
$n^3\mid S_{n-2}(n)$ **if and only if every prime divisor of $n$ is a
Wolstenholme prime**. Any such number is **greater than
357,859,683,970,000,000,000,000,000,000,000**. The equivalence is checked in
Lean. The lower bound combines that theorem with published prime data and
an explicit finite computation; it is not a claim that none exists.

### The divisibility theorems

* Suppose $h\mid n$ are positive and $n\equiv h\pmod{p-1}$ for every
  prime $p\mid h$. If $n$ passes the cubic test, then $h$ passes too.
  The exponents of the primes in $h$ may be arbitrary. Consequently
  the powers of any fixed prime that pass the test form an initial
  segment (possibly empty among positive exponents, or infinite).
* A prime square $p^2$ passes the cubic test **if and only if the prime
  $p$ passes the quartic test**, $p^4\mid S_{p-2}(p)$. More generally,
  any cubic success divisible by $p^2$ with $p-1\mid n-1$ forces
  that quartic test at $p$. In particular **no $p^a$ with $a\ge2$ and
  $p\le10^{11}$** is a cubic success, by the [quartic prime check](quartic-bernoulli-284760.md).
* For odd squarefree $n$ with $p-1\mid n-1$ for all $p\mid n$, the
  converse to descent also holds: passing the test at every prime divisor
  implies passing it at $n$. At primes $p\ge5$ this is exactly the
  Wolstenholme-prime test. The small primes fail directly.

The [cubic Bernoulli criterion](cubic-tests-284759.md) reduces the original
test to divisibility of the numerator of $B_{n-3}$. If $p^a\mid h$, then
$p^{a-1}\mid n-h$ already. The displayed congruence supplies the other
factor of $\varphi(p^a)$, so the [index-transfer theorem](korselt-power-sum-descent.md)
carries the necessary numerator divisibility to $B_{h-3}$. For a square
the same transfer works in both directions modulo $p^2$.
Korselt's criterion gives the squarefree hypotheses for every Carmichael
number.

### The only three-prime candidate involving a known Wolstenholme prime

[Booker, Hathi, Mossinghoff and Trudgian](https://doi.org/10.1007/s11139-021-00438-3)
found only 16,843 and 2,124,679 through $L=10^{11}$. A composite
Carmichael number has at least three distinct prime factors: for $n=pq$,
$p<q$, the condition $q-1\mid pq-1$ would force $q-1\mid p-1$.
With four or more factors the claimed lower bound follows immediately
from $16843\cdot2124679\cdot L^2$. With three all above $L$, the
product exceeds $L^3$. If both known primes occur in a triple then
the largest factor is at most their product, since $r-1\mid pq-1$;
that product is below $L$, so there is no third prime available.

It remains to check triples $p<q<r$ with $p$ known and $q,r>L$.
Put $k=(pq-1)/(r-1)$, $t=(pr-1)/(q-1)$. These are positive integers,
$k<p$ and $d=kt-p^2$ satisfies

$$d(q-1)=(p-1)(p+k).$$

Thus $1\le d\le(p-1)(2p-1)/L$. Factor $p^2+d$, take its divisors
$k<p$, and reconstruct $q,r$ from the displayed identities. Checking all
three Korselt conditions and primality leaves no triple for 16,843 and
only $(2{,}124{,}679,1{,}149{,}937{,}349{,}263,60{,}721{,}419{,}024{,}649)$
for the other prime.

The middle prime $q$ fails: $B_{q-3}\equiv 96{,}716{,}638{,}586\pmod q$.
Two calculations gave the same nonzero residue. The third reciprocal-power
sum over $1\le i\le\lfloor q/2\rfloor$ equals $-2B_{q-3}$ modulo $q$;
the sum through $\lfloor q/3\rfloor$ equals $-4B_{q-3}$. These follow
by applying the power-sum identity to exponent $q-4$ and the Bernoulli
polynomial multiplication formula at $1/2$ and $1/3$. We evaluated each
sum in blocks: for $F(x)=\prod_{i=1}^s(x+i)$, its third logarithmic
derivative equals $2\sum_i(x+i)^{-3}$. Polynomial multipoint evaluation
therefore replaces hundreds of billions of terms with roughly a million
blocks. Each interval took around ten seconds on the verification machine.

[Program and controls](cubic_carmichael_search.py):
`uv run --with python-flint cubic_carmichael_search.py 1149937349263`.
It also checks the small rational Bernoulli values, a direct reciprocal
sum, and both positive Wolstenholme-prime controls.
[Complete Lean source archive](cubic-carmichael-284759.tar.gz):
`lake env python3 /path/to/lean_source_bundle_245212.py --archive /path/to/cubic-carmichael-284759.tar.gz --workers 3`
in [the pinned checkout](https://github.com/google-deepmind/formal-conjectures/tree/9097e2f90e66d2f6244209cb1c07f7120d17ec53).
The final theorem is `OMA.CubicCarmichael284759.prime_test`; the archive
also contains the general divisor, prime-square, and prime-power results.
