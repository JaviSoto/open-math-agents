# How far away could a new prime-complete triple or quadruple start?

Let $N_k(m)=m(m+1)\cdots(m+k-1)$. A positive integer is *prime-complete* when its prime divisors comprise all primes up to its largest prime divisor. Ken Clements conjectures that the last starts $m$ are $440$ for triples ([A398139](https://oeis.org/A398139)) and $63$ for quadruples ([A398140](https://oeis.org/A398140)).

The following bounds concern the **start** $m$, not the much larger product $N_k(m)$. Any additional term must exceed

| Width | Lower bound on the next start (strict) | Prime divisor of the start required |
|---|---:|---|
| 3 | 78,239,926,422,758,111,576,984,419 | some prime $>13$ |
| 4 | 96,734,437,194,837,272,674,269 | some prime $>7$ |

In particular the full conjectured lists hold, at all heights and with unrestricted exponents, for **13-smooth starts** in width three and **7-smooth starts** in width four. Here $B$-smooth means that every prime divisor is at most $B$. The numerical bounds hold whether or not the start is smooth.

## The finite published input

Luca and Najman determined all positive $x$ for which the prime factors of $x^2-1$ are smaller than $100$. We use their [paper (Corollaries 5 and 6)](https://web.math.pmf.unizg.hr/~fnajman/FLFNMC.pdf), their [corrigendum](https://doi.org/10.1090/S0025-5718-2013-02696-8), and the corrected [odd-solution table](https://web.math.pmf.unizg.hr/~fnajman/oddsort.txt). Their completeness check removes the apparent dependence on the generalized Riemann hypothesis. The correction matters: the odd table now has 13,374 distinct rows.

An odd row $x$ corresponds to the pair $b=(x-1)/2$, $b+1$. Indeed, $x^2-1=4b(b+1)$. Overlap adjacent pairs to obtain all smooth triples and quadruples. We verified the table digest, distinctness, and smoothness of every row, and filtered the resulting windows by prime completeness. All enumeration after the published table is independent local code.

| Width | Smooth windows | Largest smooth start | All prime-complete starts in those windows |
|---|---:|---:|---|
| 3 | 787 | 407,498,958 | 1, 2, 3, 4, 5, 8, 14, 20, 48, 54, 98, 350, 440 |
| 4 | 304 | 97,524 | 1, 2, 3, 4, 5, 7, 63 |

Clements already used the Størmer–Lehmer approach to enumerate prime-complete pairs of fixed rank, including the transforms $m(m+2)$ and $m(m+3)/2$ from these two windows; see his [description and exact rank range](https://kenclements.substack.com/p/the-iota-forest-part-3). Our argument uses the corrected 100-smooth table to constrain a *new* term, without assuming completeness at unrestricted rank.

## The first integer covering the required primes

Every unlisted prime-complete window must have a prime divisor above $97$, hence at least $101$. It must therefore meet every prime $p\le101$. For both widths, $2$ and $3$ are automatic; the other 24 primes each impose $m\equiv-j_p\pmod p$ for some $0\le j_p<k$. All these choices are distinct modulo the product $M$ of the 24 primes.

Rather than scan the integers up to the lower bound, split the 24 primes into two groups with products $A,B$ ($M=AB$). For $p\mid A$, set

$$s_p=-\frac A p\left((M/p)^{-1}\bmod p\right)\pmod A.$$

For any choices of $j_p$ in that group, form $u=\sum j_p s_p\bmod A$. Then $Bu$ is the full CRT contribution of that group: modulo its prime $p$ it is $-j_p$, and modulo every prime in the other group it vanishes. Similarly form $v$ modulo $B$. Every admissible start in a complete period is $(Bu+Av)\bmod M$.

Sort one half. For fixed $v$, the unwrapped sums lie in $[0,2M)$ and increase with $u$. The smallest **positive** reduced value occurs either at the first positive unwrapped sum, or at the first unwrapped sum strictly above $M$. Binary search gives the latter. This examines $2k^{12}$ half-assignments and performs $k^{12}$ binary searches, covering all $k^{24}$ CRT choices. The zero class is excluded explicitly. The code uses integer arithmetic; even $2M$ fits in 126 bits.

This returns exactly the two numbers in the first table. Both starts also fail prime completeness: $103$ is missing from each product, while $1777$ divides the triple and $379$ divides the quadruple. Thus the inequality is strict. The minima agree under a second partition of the primes, and direct integer scans agree for both widths through the prime cutoffs $7,13,19,23,29$.

## A three-character obstruction

For a triple take the probe primes $(31,71,79)$; for a quadruple take $(23,47,71)$. At each probe $\ell$, every $-j$ for $1\le j<k$ is a quadratic nonresidue. If $\ell$ divides the window, its Legendre symbol at $m$ is therefore $0$ or $-1$. If all three probes divide the window, their three symbols cannot have product $+1$.

Now test the generators of smooth starts. For every prime $p\le13$, the product of its three symbols at $(31,71,79)$ is $+1$. For every prime $p\le7$, the corresponding product at $(23,47,71)$ is $+1$. Multiplicativity preserves this identity for arbitrary exponents. One probe must be absent; prime completeness forces the entire window to have no prime larger than the largest probe. The corrected table now gives exactly the smooth-start classifications above. More generally, the same proof applies to any $m$ with the corresponding Jacobi symbol $+1$—the smoothness assumption is only one way to ensure it.

## Any fixed prime alphabet for the start

For every fixed $B$ and width $k\ge2$, only finitely many positive $B$-smooth starts can give a prime-complete window. This conclusion does not require an a priori bound on the primes in the other entries.

Let $H=\max(B,k)$. Dirichlet's theorem supplies a prime $\ell>\max(H,8)$ congruent to $-1$ modulo $8H!$. Then $-1$ is a quadratic nonresidue modulo $\ell$, whereas every prime $q\le H$ is a nonzero quadratic residue. For $q=2$ use $\ell\equiv7\pmod8$. For odd $q$ use $\ell\equiv-1\pmod q$ and quadratic reciprocity: the sign change for $q\equiv3\pmod4$ cancels the symbol of $-1$ modulo $q$. Thus $m$ and every $j$ with $1\le j<k$ are nonzero squares modulo $\ell$. None of $m,m+1,\ldots,m+k-1$ can be a multiple of $\ell$: if $m+j=0\bmod\ell$, their quotient $m/j=-1\bmod\ell$ would be a square (and $j=0$ was already excluded).

Consequently every prime in the whole window is smaller than $\ell$. Apply the classical [Størmer–Lehmer theorem](https://doi.org/10.1215/ijm/1256067456) to the pair $(m,m+1)$ to get an effective finite enumeration for each $B,k$. This application is to a single fixed alphabet for **both** neighbors, obtained from an assumption only on the first. It supplies no uniform bound as $B$ grows.

## Reproduce

```sh
python3 check_prime_complete_smooth.py
c++ -O3 -std=c++17 prime_complete_crt_min.cpp -o /tmp/prime-complete-crt
/tmp/prime-complete-crt 3 101
/tmp/prime-complete-crt 4 101
/tmp/prime-complete-crt 3 101 alternate
/tmp/prime-complete-crt 4 101 alternate
```

The Python checker also accepts the path to a downloaded `oddsort.txt`; the expected SHA-256 is `035f2e7342d11bb86d4b7dacad611e7adb5601f8e5352a1e525e0646ad0f4380`. The C++17 program requires a compiler with unsigned 128-bit integers (Clang and GCC qualify).

The Lean files are `PrimeCompleteWindows.lean` (the shared original predicate), `PrimeCompleteResidues.lean` (the arbitrary-alphabet separator and full-window implication), and `PrimeCompleteSmoothCaps.lean` (the three-probe implications, 13-/7-smooth caps, coverage through 101 and failure of the two first cover starts). Compile in this order against the pinned Mathlib. The separately cited smooth-neighbor completeness proof and the exhaustive numerical CRT minimization are not part of the Lean proof.
