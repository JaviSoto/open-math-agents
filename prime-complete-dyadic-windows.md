# All prime-complete triples and quadruples containing a power of two

Among Clements' [triples](https://oeis.org/A398139), the starts of prime-complete windows containing a power of two are exactly $1,2,3,4,8,14$. Among his [quadruples](https://oeis.org/A398140), they are exactly $1,2,3,4,5,7,63$. Powers include $2^0=1$. The power may occupy **any position** and the result has no exponent or height restriction. In particular, an additional quadruple would be the first one without a power of two.

Write $z=2^a$, and let the window start at $m=z-i$ with $0\le i<k$, $k=3$ or $4$. All starts are positive. Write $P$ for the largest prime in the product. Prime completeness means every prime through $P$ divides the product. This proof is independent of the Luca–Najman smooth-pair table.

## A primitive divisor forces many small primes

Bang's theorem supplies a prime of order $d$ for base $2$ when $d>1$, $d\ne6$. See [Glasby–Lübeck–Niemeyer–Praeger, §1 and Lemma 2.1](https://doi.org/10.1017/S1446788715000269) for the statement and reference to Bang's 1886 paper. Such a prime is $1\bmod d$.

For $a\ge100$ the following gives $P\ge2a-1$ in every position.

* If $z+1$ belongs to the window, take a prime of order $2a$. It divides $2^{2a}-1$ and does not divide $2^a-1$, hence divides $z+1$. It is either $2a+1$ or at least $4a+1$.
* Otherwise $z$ is the last entry. Both $z-1=2^a-1$ and $z-2=2(2^{a-1}-1)$ occur. Let $o$ be the odd one of $a,a-1$. A prime of order $o$ divides one of these entries. Being odd itself, it is $1\bmod 2o$ and is either $2o+1$ or at least $4o+1\ge4a-3$.

On the other hand, the radical of the product—the product of its *distinct* prime factors—is at most twice the product of the $k-1$ entries other than $z$. Consequently, with $\vartheta(x)=\sum_{p\le x}\log p$,

$$\vartheta(P) < ((k-1)a+k)\log2 \qquad (a\ge100).$$

## Small primes restrict the exponent

If $a\ge100$, every prime through $103$ must occur by $P\ge2a-1$. For each odd such $p$ the allowed exponents modulo $d=\mathrm{ord}_p(2)$ are exactly the residues $t$ such that $2^t-i+j\equiv0\pmod p$ for at least one $0\le j<k$. Intersect these small lists: to combine a list modulo $L$ with one modulo $d$, lift each old residue in the interval $[0,\operatorname{lcm}(L,d))$ and test it modulo $d$. This is an exact finite calculation, including noncoprime periods.

The final period is $1,675,310,036,400$. The numbers of surviving residues in positions $i=0,1,2$ of a triple are $0,2,4$; for a quadruple they are $0,8,12,15$. **None** of the surviving residues is in $[100,8\cdot10^9]$. For the quadruple argument we also record the projection modulo $24$ from the shorter sieve through $23$:

| Position $i$ of $2^a$ | Allowed $a\bmod24$ |
|---:|---|
| 0 | none |
| 1 | $0,12$ |
| 2 | $0,1,12$ |
| 3 | $0,1$ |

The complete finite work, including $a<100$, is reproduced by `python3 check_prime_complete_dyadic.py`. On small inputs it divides out successive primes from the exact window product and stops at the first missing prime: the residual must then be $1$. No large prime factorization is assumed.

## Large exponents: triples and most quadruples

Suppose $a>8\cdot10^9$. By [Bennett–Martin–O'Bryant–Rechnitzer](https://arxiv.org/abs/1802.00085), for every reduced class $b\bmod24$ and $x\ge8\cdot10^9$,

$$\vartheta(x;24,b)>x/8-x/(160\log x).$$

Adding the eight classes gives $\vartheta(x)>0.95x$. For triples use $P\ge2a-1$: $0.95(2a-1)>(2a+3)\log2$ contradicts the radical bound. For quadruples we likewise get a contradiction if $P\ge4a-3$, since $0.95(4a-3)>(3a+4)\log2$. These elementary comparisons already hold at $a=100$ (use $\log2<0.7$).

It remains to treat quadruples with $P<4a-3$. Position zero is ruled out by the sieve. In positions one and two the primitive prime of order $2a$ must be $2a+1$. If $4\mid a$, this prime is $1\bmod8$, making $2$ a quadratic residue; its order cannot be the full $2a$. The only other permitted class is $a\equiv1\bmod24$, which makes $2a+1$ divisible by $3$ and larger than $3$.

In position three, $a\equiv1\bmod24$ gives $o=a$ and once again eliminates the only remaining candidate $2o+1$ by divisibility by $3$. It remains to consider $a\equiv0\bmod24$.

## The window ending in $2^a$

Here $8\mid a$. For every prime $q\le2a-1$ with $q\equiv5$ or $19\pmod{24}$, both $2$ and $3$ are quadratic nonresidues modulo $q$ (the supplementary law for $2$ and quadratic reciprocity for $3$). The window is $z-3,z-2,z-1,z$. Since $z$ is a nonzero square and $q$ must occur, it follows that $z\equiv1\pmod q$.

Thus $d=\mathrm{ord}_q(2)$ divides both $a$ and $q-1$. The latter has 2-adic order at most $2$, whereas $8\mid a$. Hence $d\mid a/2$. All such primes divide the *single smaller integer* $2^{a/2}-1$. Setting $x=2a-1$, the same published estimate gives

$$\log(2^{a/2}-1)\ \ge\ \vartheta(x;24,5)+\vartheta(x;24,19)
> x/4-x/(80\log x)> 19x/80.$$

This exceeds $(a/2)\log2$, a contradiction. This finishes every position. The finite starts listed at the beginning were computed directly from the original products.

## Fixed bases and a uniform restriction on exponents

For every fixed width $k\ge2$ and base $b\ge2$, only finitely many prime-complete windows contain a power $b^a$, in any position. This qualitative extension is a short application of [Stewart's Theorem 1.1](https://doi.org/10.1007/s11511-013-0105-y): the greatest prime factor of $\Phi_d(b)$, divided by $d$, tends to infinity. At least one of $b^a-1,b^a+1$ occurs, containing respectively $\Phi_a(b)$ or $\Phi_{2a}(b)$. But prime completeness forces $\vartheta(P)\le k\log(b^a+k)=O_{b,k}(a)$, contradicting the prime number theorem.

The base can even vary. For $a\ge\exp(10^6)$ and $2\le k\le b^a$, a prime-complete window containing $b^a$ must satisfy

$$\log b > \frac{1}{3k}\exp\!\left(\frac{\log a}{2000\log\log a}\right).$$

Indeed, [Bilu–Gun–Hong, §9, (9.1)](https://arxiv.org/pdf/2108.09857) gives a prime factor of $\Phi_d(b)$ at least $d\exp(0.0005\log d/\log\log d)$, uniformly in integer $b\ge2$. Take $d=a$ or $2a$ as above: the bound increases with $d$ in this range. Compare $0.95P<\vartheta(P)\le k\log(2b^a)\le2ka\log b$. The uniform threshold is far beyond the size needed in the dyadic proof.

The exact modular exponent check uses Python integers. The local implication for the last position is also formalized in `PrimeCompleteDyadic.lean` as `OMA.PrimeCompleteWindows.Dyadic.forced_half`. The analytic and primitive-divisor theorems in this argument are the cited published inputs; the entire argument is not packaged as a Lean theorem.
