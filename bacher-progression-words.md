# The finite words of Bacher's quotient on arithmetic progressions

For even $N\ge2$ let $Q(N)=\gcd(N-1,|\operatorname{num}(B_N/N)|)$, the quotient behind [A090496](https://oeis.org/A090496). Choose an arithmetic progression of even indices and read its successive values of $Q$. Which finite strings of prescribed values can it spell?

For example, $37,1,37$ occurs at $N=1148,1814,2480$. The string $37,37,1$ cannot occur at any positive step. Among strings using only $1$ and $37$, there are exactly **1,483** possible strings of *every* length $k\ge666$. With the four letters $1,37,59,2183$, there are exactly **2,670,883** of every length $k\ge1711$. Both stabilization thresholds are sharp.

This bounded number of words holds for **every** fixed finite alphabet. We give a finite arithmetic test that decides occurrence. A string passing the test occurs on $\gg X^2/(\log X)^k$ progressions with last index at most $X$; the start and positive step both vary. The proof uses the unconditional theorem on finite-complexity systems of linear forms in primes.

## A finite test independent of string length

Let $A$ be a finite nonempty set of positive integers. Choose a positive even $L$ with these properties:

1. Every $m\in A$ divides $L$.
2. For each prime $p\mid L$, $p-1\mid L$ and $pm\mid L$ for every $m\in A$.

One choice is $L=(\max(2,\max A)!)^2$. For odd residues $z$ modulo $L$ define

$$C_L(z)=\gcd\bigl(z,L,|\operatorname{num}B_{1+z}|\bigr),\qquad 1\le z<L.$$

For every odd residue $a$ and even residue $b$ modulo $L$, form the periodic sequence $j\mapsto C_L(a+jb)$, reducing the argument modulo $L$. A word $(m_0,\ldots,m_{k-1})$ in $A$, $k\ge1$, occurs on a positive-step arithmetic progression if and only if

$$C_L(a+jb)=m_j\qquad(0\le j<k)$$

for at least one of these pairs. Starting a word anywhere in a periodic sequence just changes $a$. Compute $C_L$ once for the alphabet, regardless of how long a word is subsequently tested.

In particular, for all $k\ge L$ the number of realizable words of length $k$ is the same: it is the number of distinct full periodic sequences in this list taking values entirely in $A$, with their starting positions distinguished. A first block of length $L$ determines the whole periodic sequence. If two actual progressions have the same such block, they even agree at any later position where *both* values return to $A$, irrespective of the intervening values. Individual infinite positive-step progressions eventually take values outside any fixed alphabet, by the [unbounded-prime-factor theorem](kellner-four-and-unbounded.md); the recurrence assertion here concerns each finite block.

### Necessity and the extra digit

Write $d=N-1$. Since $\gcd(N,d)=1$, $Q(1+d)=\gcd(d,|\operatorname{num}B_{1+d}|)$. The [Kummer clipping lemma](exact-bacher-quotients.md) makes $\gcd(Q(1+d),L)=C_L(d\bmod L)$ periodic at all odd $d$. Thus occurrences give passing residue pairs. Furthermore, when $C_L(d)=m\in A$, the part of $Q(1+d)$ supported on primes dividing $L$ is **exactly** $m$: for each $p\mid L$ the truncation extends at least one digit past $v_p(m)$. This observation permits increasing the prime exponents of $L$ in simultaneous constructions.

### Sufficiency and the number of occurrences

Fix a passing pair $(a,b)$. Put $M=\operatorname{lcm}(L,k!)$, $T=M^{k+1}$. First choose $(a_0,b_0)\equiv(a,b)\bmod L$ with $a_0\equiv1,\ b_0\equiv0\bmod p$ at every *new* prime $p\mid M$ with $p\nmid L$. These conditions are compatible by CRT. We may choose natural representatives.

Set $B=b_0$ and choose $A_0=a_0+Mc$ so that none of the $k$ integers $d_j=A_0+jB$ is divisible by $p^{v_p(T)}$ for any $p\mid M$. Indeed, with $\beta=v_p(M)$, each $j$ rules out at most one residue of $c$ modulo $p^{k\beta}$: it rules out none unless $p^\beta\mid a_0+jB$. Since $p^{k\beta}>k$, choose an allowed residue independently for each $p$ and apply CRT. Let $t_j=\gcd(d_j,T)$. Now

$$p\mid T \quad\Longrightarrow\quad p\mid T/t_j,\qquad p\nmid d_j/t_j.$$

The clipping at $T$ still gives $m_j$: the old primes give exactly their prescribed contributions by the extra digit and no new prime divides $d_j$. Both $M$ and $T$ contain the predecessors of their prime divisors.

Consider the $k$ positive affine-linear forms in two variables

$$F_j(u,v)=d_j/t_j+(T/t_j)(u+jv).$$

For $p\mid T$ all forms are nonzero constants modulo $p$. For $p\nmid T$ we have $p>k$, and each form vanishes on one of the $p$-point lines in $\mathbb F_p^2$. Their union misses some point. The forms have pairwise nonproportional linear parts since their slopes $j$ are different. The [Green–Tao theorem on linear equations in primes](https://annals.math.princeton.edu/2010/171-3/p08) gives $\gg_{k,A_0,B,T}Y^2/(\log Y)^k$ pairs $Y\le u,v\le 2Y$ with every $F_j(u,v)$ prime. Its two inputs in arbitrary finite complexity were proved in [Green and Tao, *The Möbius function is strongly orthogonal to nilsequences*](https://annals.math.princeton.edu/2012/175-2/p03), and the [inverse theorem of Green, Tao and Ziegler](https://arxiv.org/abs/1009.3998). Local factors are positive by the tests just given; away from the finite set of primes dividing coefficients or differences of slopes they are $1+O_k(p^{-2})$. The positive box has nonzero real volume.

For sufficiently large $Y$ each prime $F_j$ contributes nothing to $Q(1+t_jF_j)$ by the [large-prime exclusion on a fixed ray](exact-bacher-quotients.md): at such a prime its Bernoulli index reduces to $1+t_j$ and the finitely many possible prime divisors of that fixed numerator are excluded. Consequently $Q(1+t_jF_j)=m_j$ simultaneously. The original increments are exactly $(A_0+Tu)+j(B+Tv)$. Choosing $Y$ a sufficiently small fixed multiple of $X$ gives the claimed lower bound with last index at most $X$ and distinct start/step pairs.

## Exact alphabets at 37 and 59

Write $N=2h$. At 37 the sole irregular branch is 32 and its [local height](bacher-local-heights.md) is one. Hence $37\mid Q(2h)$ exactly for $h\equiv574\bmod666$, and $37^2$ never divides this quotient. At 59 the sole branch is 44 of height one: $59\mid Q(2h)$ exactly for $h\equiv1269\bmod1711$, and $59^2$ never divides it. To check the heights one only needs the sum

$$p^{-1}\sum_{u=1}^{p-1}u\,(u^{p^2})^{\ell-1}\pmod{p^2},$$

where the sum before division is computed modulo $p^3$. Here $u^{p^2}$ is the Teichmüller lift modulo $p^3$. The only nonunit values on the nonzero even branches are $851=23\cdot37$ and $1180=20\cdot59$ respectively.

A marker $h\equiv c\bmod P$ along $h=h_0+js$ either never appears or appears precisely in one residue class of positions modulo $e=P/\gcd(s,P)$. Conversely every residue class modulo each $e\mid P$ can be chosen: take $s=P/e$ and $h_0\equiv c-js\bmod P$ with $j$ the desired first marked residue. An empty marker is realized by $s\equiv0\bmod P,\ h_0\not\equiv c\bmod P$.

For the alphabet $\{1,37\}$ these are **all** restrictions: a word is possible exactly when its $37$ positions are empty or the intersection of its index interval with one residue class modulo some $e\mid666$. Indeed the closed modulus $L=36\cdot37^2$ works in the general test; its remaining primes 2 and 3 never divide any $Q(2h)$. With $\{1,59\}$ one can likewise use $L=58\cdot59^2$ except that the predecessor $29-1=28$ must also divide $L$: take $L=\operatorname{lcm}(58\cdot59^2,28,6)$. Its additional primes $2,3,7,29$ are regular or excluded by parity. Every choice of the half-index residues lifts to $d=2h-1$, step $2s$. The same argument for the four-letter alphabet uses the least common multiple of these two moduli. It meets the extra-digit condition also at $m=37\cdot59$, and all remaining prime divisors are regular.

The two marker systems can be chosen independently since $\gcd(666,1711)=1$: apply CRT separately to $h_0$ and $s$. Their ordered pair uniquely specifies the letter $1,37,59,$ or $2183$. Over a full period $P$ a single marker has $1+\sum_{e\mid P}e$ distinct words: one empty, and $e$ cyclic phases at each period $e$. Different $e$ have different numbers of marks. At length $P-1$ the last singleton and the empty word are indistinguishable, so stabilization starts exactly at $P$. The counts for $P=666=2\cdot3^2\cdot37$ and $1711=29\cdot59$ are $1483$ and $1801$; their product yields the four-letter count at every length $\ge1711$.

## Verification

The [finite verifier](bacher_ap_words.py) independently checks the Bernoulli irregular branches and the second $p$-adic digit, enumerates every offset and step at both periods, and computes the original Bernoulli ratios for examples of all six possible length-three words over $\{1,37\}$. Run:

~~~sh
uv run --with python-flint python bacher_ap_words.py
~~~

The [Lean source](BacherAPWords.lean) proves the original-index clipping necessity, stability under increasing exponents, common-block rigidity (even after intervening values outside the alphabet), and simultaneous transfer from sufficiently large prime values of the displayed forms. The analytic theorem on primes is cited above, not formalized here. Add module BacherAPWords after BacherExactOriginal in the [base replay](bacher-exact-range-lean.tar.gz). All four declarations use only the standard axioms.
