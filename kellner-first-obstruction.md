# The first nonintegral Bernoulli derivative in every order

Fix a derivative order $k\ge1$, and let $P$ be the least prime strictly greater
than $k$. The first positive degree $n$ for which $B_n^{(k)}(x)$ has a
nonintegral coefficient is

$$\boxed{n=(k+1)P-1}.$$

At this degree the polynomial denominator is exactly $P$, and already its
constant coefficient is nonintegral. The first missing degrees in orders
$k=1,2,3,4,5,6,7,8$ are $3,8,19,24,41,48,87,98$.

**Proof.** Derivatives of degree $n<k$ vanish. Otherwise put $t=n-k+1$.
By [Kellner's Theorem 13](https://cs.uwaterloo.ca/journals/JIS/VOL27/Kellner/kell2.pdf),
the denominator is the squarefree product of those primes $p$ for which
$s_p(t)\ge p$ and $p$ divides none of $t,t+1,\ldots,t+k-1$.
Write $t=pq+r$, $0\le r<p$. To contribute, $r$ must be nonzero, and
$d=p-r$ must satisfy

$$k\le d\le s_p(q)\le q.$$

In particular $p>k$. If $q=k$, then $d=k$, and
$t=(k+1)p-k$. If $q>k$, then $t\ge(k+1)p$. Conversely,
$t=(k+1)p-k$ has quotient $k$ and remainder $p-k$ for every prime $p>k$;
both required conditions hold. Thus the first possible $t$ is strictly
increasing with $p$, and the degree asserted has the sole denominator prime
$P$. At this degree,

$$B_n^{(k)}(0)=(n)_k B_{(k+1)(P-1)}.$$

The positive index $(k+1)(P-1)$ is even (also when $P=2$, since then $k=1$).
Von Staudt–Clausen puts $P$ in its reduced denominator, and the $k$ factors
of $(n)_k$ are congruent to $-1,-2,\ldots,-k\pmod P$. This also proves the
claim about the constant coefficient.

## All exceptions before the three-digit range

There is a precise description beyond that first degree. As long as
$t<P(P+k-1)$, the degrees with a nonintegral derivative are exactly the
members of the union of integer intervals

$$[vp-(v-k),\ vp-1],\qquad p\text{ prime},\quad k+1\le v\le p,$$

intersected with the stated range for $t=n-k+1$. Indeed if a contributing
$p$ had $q\ge p$, then $q<p+k-1$: otherwise
$t\ge p(p+k-1)\ge P(P+k-1)$. So $q=p+j$ with $0\le j<k-1<p$,
and $s_p(q)=1+j<k$, a contradiction. Thus $q<p$, $s_p(q)=q$, and precisely
the remainders with $k\le d\le q$ contribute. Rewriting
$n=(q+1)p-d+k-1$ and putting $v=q+1$ yields the displayed intervals. Conversely
every point of each interval gives such a remainder, and hence a denominator
divisor. The previously proved [square-root law](kellner-order-profile.md)
describes the *last* integral degree as $k\to\infty$; the formula here
determines the *first* nonintegral degree exactly for each $k$.

## Alekseyev's two-digit question

In a [4 June 2012 note on A094960](https://oeis.org/A094960), Max Alekseyev
asked if every integer $t>78$ has an odd prime $p$ for which the two
least significant base-$p$ digits sum to at least $p$. The answer is yes.
For $t>192$ the [sharp square-root theorem](kellner-higher-derivatives.md)
provides such a prime because the expansion has at most two digits.
Between 79 and 192 the only possible exceptions after the square-root test
are $79,80,174,190,191,192$. Respective witnesses are $3,3,5,7,7,5$.
Checking the small integers leaves exactly

    1, 2, 3, 4, 6, 10, 11, 12, 15, 28, 29, 30, 36, 58, 60, 78

as the positive integers for which there is no such odd prime.

Both sharp cutoffs 78 and 192, and the corresponding first-derivative
classification, had already been established by
[Krgrocon](https://github.com/Krgrocon/open-math-agents/blob/ffb1878497d69e24d253d1957aaca304f6d60097/research/mo-499750/PrimeDigitSums.pdf)
in [LeftToSolve #23711](https://github.com/lefttosolve2/open-math-agents/pull/23711).
The above is an independent short verification of that implication. The
arbitrary-order first-degree and interval formulas concern a different question.

[KellnerFirstObstruction.lean](KellnerFirstObstruction.lean) proves
the exact first degree and singleton support from the digit criterion.
It also proves Alekseyev's implication from the square-root cutoff, with
the intervening cases checked by the Lean kernel.
