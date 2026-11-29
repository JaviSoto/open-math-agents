# The three-almost-prime case of Clements' triple and quadruple conjectures

Let $\Omega(u)$ count prime factors **with multiplicity**, with $\Omega(1)=0$. Call a positive integer *prime-complete* when its distinct prime divisors are an initial segment $2,3,\ldots,p$. We prove the following cases of the original [A398139](https://oeis.org/A398139) and [A398140](https://oeis.org/A398140) conjectures.

* If $m(m+1)(m+2)$ is prime-complete and $m>440$, then **each** of $m,m+1,m+2$ has at least four prime factors counted with multiplicity.
* If $m(m+1)(m+2)(m+3)$ is prime-complete and $m>63$, the same is true of **each** of its four factors.

Equivalently the conjectured maxima hold at **all heights** if even one entry is a semiprime, prime cube, product of three distinct primes, or any number with $\Omega\le3$. Repetitions are allowed. This condition includes composite-only windows: $440,441,442$ qualifies because $442=2\cdot13\cdot17$, and $63,64,65,66$ because $65=5\cdot13$. The triple at $350$ illustrates the distinction: $350,351,352$ each has at least four prime factors, despite being an actual term. No bound on the prime factors of the *other* entries is assumed.

## Why finitely many small primes suffice

Pad a chosen entry $u$ with factors $1$ to write $u=abc$ with each of $a,b,c$ prime or $1$, and make $c$ largest. Let $N$ be the original three- or four-factor product. Then $m\le c^3$, so $N\le(c^3+3)^4$. If $c$ is prime it divides $N$, hence its primorial $P(c)=\prod_{p\le c}p$ divides $N$.

For every prime $c>53$ we have $P(c)>(c^3+3)^4$. Here is the explicit test used by the proof:

1. Check primes between 53 and 128 directly, including 59. For $128\le n<8192$, the single inequality $P(128)>8195^{12}$ proves $P(n)>(n+3)^{12}$.
2. For $n\ge8192$, set $a=\lfloor n/2\rfloor\ge4096$. Bertrand gives a prime between $a$ and $2a$, so $P(n)\ge aP(a)$. Since $n+3\le2(a+3)$ and $2^{12}=4096$, strong induction propagates $P(n)>(n+3)^{12}$. Finally $(n^3+3)^4\le(n+3)^{12}$.

Thus $a,b,c$ belong to a list of just 17 atoms: $1$ and the primes through 53. For each such $abc$ and each possible offset $i$ in the window, consider $m=abc-i$. When $m$ exceeds the conjectured bound, the verifier shows either $P(c)\nmid N$ or it finds a prime $q$ missing from $N$ and a larger prime $p$ dividing $N$. A fixed list of 52 pairs $(q,p)$ suffices after the primorial test. Lean checks primality, the inequalities, the divisions and exhaustive coverage. The search program used to find the pairs is not a premise of the theorem.

## Any prescribed prime-factor budget

For every $e\ge1$ there is also a computable height above which **every entry** in a qualifying window has more than $e$ prime factors with multiplicity. The bound is intentionally coarse. Define

$$H(0,K)=K+2,\qquad H(t+1,K)=2\max\{4,H(t,K2^{t+2})\}.$$

Bertrand and induction give $K(n+3)^t<P(n)$ for $n\ge H(t,K)$. If $\Omega(u)\le e$ and the largest prime factor of $u>1$ is $p$, then $m\le u\le p^e$. Prime-completeness requires $P(p)\mid N$, whereas $N\le(p+3)^{4e}$. Consequently $p<H(4e,1)$ and $m\le H(4e,1)^e$. This is an effective cutoff for each chosen $e$; it does **not** give a global cutoff independent of $e$. The useful small constants for $e=3$ above come from the sharper certificate, not this recursion.

## Verification and context

[PrimeCompleteAlmost.lean](PrimeCompleteAlmost.lean) proves the sharp bounds. [PrimeCompleteFactorBudget.lean](PrimeCompleteFactorBudget.lean) expresses them using the length of the actual prime factorization and proves the computable cutoff. They depend on [PrimeCompleteWindows.lean](PrimeCompleteWindows.lean) and pinned Mathlib. The finite subcertificates use Lean's kernel, without native decision or additional axioms.

An independent smallest-prime-factor sieve, [check_prime_complete_almost.py](check_prime_complete_almost.py), evaluates **every** original start through $53^3=148877$, not just products from the certificates. Run `python3 check_prime_complete_almost.py`. It finds the complete OEIS lists in that interval; the sublist whose windows have an entry with at most three prime factors omits only $350$ for triples and omits no listed quadruple.

The original OEIS entries already reduce both problems to the consecutive-pair sequence [A141399](https://oeis.org/A141399). [Clements' rank-wise solver](https://github.com/kenatiod/Nr_Solver) and [his later discussion of the two interval tables](https://kenclements.substack.com/p/the-iota-forest-part-2) are pertinent prior work. Those calculations and the related [composite-only listing](https://oeis.org/A392163) were not assumed here. The remaining possibility is a prime-complete window of integers all having at least four prime factors, with no uniform upper bound on those multiplicities.
