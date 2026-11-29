# Which values does Bacher's Bernoulli quotient take?

For even $N\ge2$, let $A_N=|\operatorname{num}(B_N/N)|$ and $Q(N)=\gcd(N-1,A_N)$. This is the numerator ratio in [OEIS A090496](https://oeis.org/A090496) with index $N/2$. [Kellner](https://arxiv.org/pdf/math/0410297) gave local criteria for specified prime factors of the quotient and for its proposed first prime occurrences. Here we characterize **exact** quotient values by a finite test. A single prime cofactor removes all potential unwanted divisors. The [first undefined term of A092291](first-undefined-a092291.md) is a numerical application of the local obstruction idea.

## A finite test, with a prime progression of witnesses

Let $m\ge1$. Choose a positive even multiple $L$ of $m$ such that $q-1\mid L$ for every prime $q\mid L$. For example $(\max(2,m))!$ always works. A smaller choice starts at $\operatorname{lcm}(2,m)$ and repeatedly takes the least common multiple with the predecessors of its prime factors. This stops: newly introduced primes get smaller at every step in their chain of origin; the exponents added at a given prime are bounded by those in the finitely many predecessors.

**Theorem 1.** The value $m$ occurs if and only if some odd $1\le r<L$ satisfies

$$\gcd\bigl(\gcd(r,L),|\operatorname{num}(B_{r+1})|\bigr)=m.$$

For every passing $r$, set $t=\gcd(r,L)$. Every sufficiently large prime $s$ in the single class

$$s\equiv r/t\pmod{L/t}$$

satisfies $Q(1+ts)=m$ and $ts\equiv r\bmod L$. The same test decides occurrence inside any prescribed index progression: include its modulus in $L$ before closing under predecessors, and restrict the residues $1+r$ accordingly.

**Proof.** Write $d=N-1$. Since $d$ and $N$ are coprime, dividing $B_N$ by $N$ does not change its numerator's gcd with $d$. Define $C_L(d)=\gcd(d,L,|\operatorname{num}(B_{1+d})|)$. For an odd $d$ and a prime power $q^a\mid\gcd(d,L)$, one has $q\nmid1+d$. If $q-1\mid1+d$, von Staudt–Clausen rules out a numerator factor $q$. In every other branch, [Kummer's congruence (3.1)](https://arxiv.org/pdf/math/0410297#page=4) makes the test for $q^a$ depend only on $1+d\bmod\varphi(q^a)$: its Euler factors are units and $q\nmid1+d$. Since $q^{a-1}$ and $q-1$ are relatively prime and both divide $L$, their product $\varphi(q^a)$ divides $L$. Thus $C_L(d)$ depends only on $d\bmod L$. If $Q(1+d)=m$, clipping to $L$ loses no factor of $m$, proving necessity.

Conversely, $\gcd(r/t,L/t)=1$, so Dirichlet gives infinitely many primes $s$ in the stated class. Take $s$ larger than $t+2$ and $|\operatorname{num}(B_{1+t})|$. This numerator is nonzero because $t+1$ is positive and even. The indices $1+ts$ and $1+t$ agree modulo $s-1$; since $0<1+t<s-1$, Kummer's first congruence rules out $s\mid A_{1+ts}$. Now $ts\equiv r\bmod L$ and $\gcd(ts,L)=t$. The only possible factor of $Q(1+ts)$ outside $t$ was $s$. Thus $Q(1+ts)=C_L(ts)=C_L(r)=m$.

In particular, whenever a progression contains one occurrence, there are $\gg X/\log X$ occurrences up to $X$ within that progression, by the prime number theorem in the **fixed** reduced class above. The implicit constant can depend on the progression and on $m$. The finite test need not be a fast way to find the least occurrence; for large $L$ it can be much faster to examine forced prime divisors directly.

## An exact successor with just one new prime

**Theorem 2.** Suppose $Q(N_0)=m$ in an arithmetic progression $\mathcal A$ of even positive indices. For arbitrarily large primes $P$, the exact value $mP$ also occurs in $\mathcal A$.

Write $d_0=N_0-1$ and choose a prime $R$ greater than $d_0,A_{N_0}$, the progression modulus, and any prescribed cutoff. Consider $E_j=1+d_0 R^{Hj}$. For each prime $\ell<R$, we can make the $\ell$-part of $A_{E_j}$ equal that of $A_{N_0}$ for every $j$. In the branch $\ell-1\mid N_0$, it suffices to hold the index fixed modulo $\ell-1$. Otherwise the divided Bernoulli number at $N_0$ is $\ell$-integral; if its valuation is $v$, fix the index modulo $\varphi(\ell^{v+1})$ and apply Kummer at order $v+1$. The Euler factors are units. All these moduli and the progression modulus are coprime to $R$, so one positive exponent $H$ achieves them all. At $R$ itself, $E_j\equiv N_0\bmod(R-1)$, and $R\nmid A_{N_0}$. Consequently $R\nmid A_{E_j}$ as well.

The entire part of $A_{E_j}$ supported at primes $\le R$ is now the fixed integer $A_{N_0}$. But for positive even $E$,

$$A_E\ge |B_E/E|=\frac{2(E-1)!\,\zeta(E)}{(2\pi)^E}\longrightarrow\infty.$$

Choose $E=E_j$ with $A_E>A_{N_0}$ and a prime $P>R$ dividing $A_E$. Set $D=E-1=d_0R^{Hj}$. The old prime factors keep their contributions and $R$ contributes nothing, so $Q(1+D)=m$. Every prime divisor of $D$ is smaller than $P$.

Choose $M$ divisible by $P-1$, the progression modulus, and $\varphi(q^a)$ for every $q^a\parallel D$, for example their least common multiple. Then $P$ is coprime to $M$. Take arbitrarily large primes $s$ with $Ps\equiv1\bmod M$. The new index $N=1+DPs$ is in $\mathcal A$. For each $q^a\parallel D$, the Kummer branch and every divisibility test through $q^a$ are unchanged from $1+D$. At $P$ the index agrees with $1+D$ modulo $P-1$, and $P$ divides $N-1$ exactly once. The only remaining prime is $s$, which is ruled out by comparison with the fixed index $1+DP$ as in Theorem 1. This gives the exact identity $Q(N)=mP$.

Starting with $Q(2)=1$ gives infinite branches of squarefree exact values with one prime added at a time. Every attained value has infinitely many such successors, even if its original value had repeated prime factors. No nonempty level set of $Q$ is eventually periodic: Theorem 1 gives infinitely many occurrences, while Theorem 2 precludes an entire infinite progression of one value.

## Formal verification

[The source archive](bacher-exact-range-lean.tar.gz) includes all project-specific Lean sources and a replay script. The formal results are **Theorem 1** for Bacher's original divided numerator and its individual prime-ray assertion; both use only the three standard Lean axioms. Theorem 2 and the counting corollary are proved in this note.

Unpack the archive and run `sh replay_bacher_exact.sh /path/to/formal-conjectures` against a configured [formal-conjectures checkout at the verified revision](https://github.com/google-deepmind/formal-conjectures/tree/9097e2f90e66d2f6244209cb1c07f7120d17ec53). The final declarations are `OMA.BacherExactOriginal.factorial_test` and `OMA.BacherExactOriginal.prime_ray`.
