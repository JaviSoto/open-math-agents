# The first Bernoulli derivative obstruction at each digit length

Fix a derivative order $k\ge1$, and let $P$ be the least prime strictly
greater than $k$. For each $j\ge2$, the first degree $n$ whose $k$-th
Bernoulli derivative has a denominator prime $p$ for which $t=n-k+1$ has
**at least $j$ base-$p$ digits** is

$$\boxed{n=P^{j-1}+kP-1.}$$

At this degree $P$ is the unique denominator prime of the prescribed
digit length. There may be other denominator primes of shorter digit
length. For $j=2$ the result is the [first obstruction of any kind](kellner-first-obstruction.md).
For $j=3$ it says that the first obstruction at or below the square root
of $t$ occurs at $P(P+k)-1$.

## Finding the first possible digit carry

By [Kellner's Theorem 13](https://cs.uwaterloo.ca/journals/JIS/VOL27/Kellner/kell2.pdf),
write $t=pq+r$, $0\le r<p$. A denominator prime has $r>0$ and satisfies

$$k\le p-r\le s_p(q),$$

where $s_p$ is digit sum. It follows that $p>k$. The minimum-length
condition is $q\ge p^{j-2}$. Set $v=p^{j-2}$. For
$q=v,v+1,\ldots,v+k-1$, the digit sum is $1+(q-v)$: when $j=2$
the quotient is a single digit, and otherwise the first and last digits
are in different positions. Therefore the first possible quotient is
$v+k-1$. At that quotient the carry distance must be exactly $k$, so
$r=p-k$. Larger quotients give larger translated degrees, even with
remainder zero. Thus for this prime the minimum is

$$t=p(v+k-1)+p-k=p^{j-1}+kp-k.$$

It is attained since the chosen quotient has digit sum $k$. This minimum
increases strictly with $p$, so the smallest prime greater than $k$ wins.

[KellnerFirstByDigits.lean](KellnerFirstByDigits.lean) proves the result
as an equivalence about the denominators of coefficients of Mathlib's
actual rational Bernoulli polynomial and its iterated derivative. There
is no decimal approximation or unproved identity. A separate exact scan
checked every earlier degree for orders 1–10 and lengths 2–4, plus the
small endpoints using rational coefficients directly.
