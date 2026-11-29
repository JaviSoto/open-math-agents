# Prime-complete triples and quadruples

A positive integer is *prime-complete* if, whenever a prime divides it, every smaller prime also divides it. Ken Clements conjectures that the largest start of a run of three consecutive positive integers whose product is prime-complete is **440**, and for four integers **63**. The [three-factor statement](https://github.com/lefttosolve2/open-math-agents/blob/main/statements/oeis-a398139.lean) and the [four-factor statement](https://github.com/lefttosolve2/open-math-agents/blob/main/statements/oeis-a398140.lean) use precisely this definition. Here are two unconditional consequences for the original starts, with no bound on the number of distinct primes.

## Few potential starts at every height

For each fixed $k\in\{3,4\}$ and $\epsilon>0$, the number of starts $m\le X$ with prime-complete $m(m+1)\cdots(m+k-1)$ is $O_{k,\epsilon}(X^\epsilon)$. This is a sparsity estimate; the two conjectured absolute maxima do not follow from it.

The checked finite version is stronger in generality. Let $A$ consist of positive prime-complete integers at most $B^d$, where $d\ge1$. Then

$$|A|\le (B+1)\,B\,d^{d^d}.$$

To see this, take a member $w$ with the most distinct prime divisors; the empty family is immediate. The prime supports are initial segments of the primes, so every member is supported on $S=\{p:p\mid w\}$. For each $n\in A$, write every exponent as $d q_p+r_p$ with $0\le r_p<d$. Record $u=\prod p^{q_p}$ and the vector $(r_p)_{p\in S}$. These data recover $n$, and $u^d\le n\le B^d$. There are at most $B+1$ possible $u$ and $d^{|S|}$ vectors. For the primes $p\ge d^d$ in $S$, say $b$ of them, $(d^b)^d\le\prod p\le w\le B^d$. There are at most $d^d$ smaller primes. Thus $d^{|S|}\le d^{d^d} B$.

The window product strictly increases with its start. If its last factor is at most $B^t$, the product is at most $B^{kt}$; apply the finite theorem with $d=kt$. For the stated asymptotic, take any integer $t>2/\epsilon$ and $B=\lceil(X+k)^{1/t}\rceil$. The constants in this elementary estimate are deliberately loose. The argument uses no estimates for the primes and no fixed smoothness or support assumption. [PrimeCompleteWindows.lean](PrimeCompleteWindows.lean) proves the finite bound and both original-product applications.

## Which permitted runs can contain a prime?

For three factors the only starts containing a prime are **1, 2, 3, 4, 5**; for four, **1, 2, 3, 4, 5, 7**. Thus every remaining candidate for either conjecture is a run of composite numbers entirely inside a prime gap.

Write $P(a)=\prod_{p\le a}p$. For $a\ge16$, Bertrand’s theorem gives a prime in $(a,2a]$, so $P(2a)\ge16P(a)$. One finite comparison $P(32)>66^4$ proves $P(m)>(m+3)^4$ for $32\le m<64$. For larger $m$, put $a=\lfloor m/2\rfloor$; then $(m+3)^4\le16(a+3)^4<16P(a)\le P(m)$. If a prime $p\ge m$ divided a prime-complete window product $N$, then $P(m)\mid N$, contradicting $N\le(m+3)^4$. The remaining range $m<32$ is finite. The two exact classifications are the kernel statements `three_prime_exact` and `four_prime_exact` in [PrimeCompletePrimeGap.lean](PrimeCompletePrimeGap.lean). A direct integer factorization check through 10,000 also reproduces the OEIS lists, with the same prime-containing starts.

## What is already known

The [A398139 entry](https://oeis.org/A398139) and [A398140 entry](https://oeis.org/A398140) already give exact transformations to the consecutive-pair sequence [A141399](https://oeis.org/A141399), using $m(m+2)$ and $m(m+3)/2$, respectively. Neither transformation, nor the observation that composite-only runs matter, is attributed to the present work.

Størmer’s theorem bounds pairs with both members supported on a **fixed** set of primes; it does not bound the greatest prime of an arbitrary prime-complete pair. See Lehmer, [*On a problem of Størmer*](https://doi.org/10.1215/ijm/1256067456), and Conrey, Holmstrom and McLaughlin, [*Smooth Neighbors*](https://doi.org/10.1080/10586458.2013.768483). Clements’ [search code](https://github.com/kenatiod/Nr_Solver) takes the prime rank as an input. His [earlier public discussion](https://kenclements.substack.com/p/on-primecomplete-products-of-consecutive) asserts termination, while his [discussion of the triple and quadruple intervals](https://kenclements.substack.com/p/the-iota-forest-part-2) explicitly describes the numerical case as heuristic. The [related composite-only entry A392163](https://oeis.org/A392163) labels its list complete; the two later entries for the precise three- and four-term products still state their maxima as conjectures. For that reason the composite-only list is not an assumption of either theorem here. We found no independently verified all-rank proof of 440 or 63. The elementary bound above makes no priority claim concerning bounds for the parent sequence of [all prime-complete integers](https://oeis.org/A055932).
