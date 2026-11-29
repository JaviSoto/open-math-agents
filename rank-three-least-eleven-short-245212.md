# The two unknown exponents at the exceptional prefix 2¹¹·11¹¹

For OEIS A245212 put $W(n)=\sum_{s\mid n}s\tau(s)$. Its defining equality is
$W(n)+\sigma(n)=2n\tau(n)$. An earlier [complete exact calculation](rank-three-least-eleven-high-245212.md)
excluded every solution with three odd prime factors, least odd prime 11 and
dyadic order at least 11. Most of the calculation was devoted to the one
prefix $h=2^{11}11^{11}$. The new bound below replaces that part by a short
standard-library Python calculation. It uses no numerically approximated roots.

Write $n=hq^b r^d$ where $11<q<r$ are primes and $b,d>0$.
Let $A=W(h),\ S=\sigma(h),\ H=2h\tau(h)$ and $G=H-A$. At this prefix
$A=168275719170202986,\ S=1285186420266840,\ H=168283670806462464$.
For $q\le 50000$, the original equality implies

**$b\le21$ or $d\le8$.**

Together with $d\le b+23,\ b\le14d+10$, this gives $b\le122,\ d\le44$.
The proof of the new alternative is `OMA.RankThreeElevenJointRound245212.original`,
checked in Lean 4.33.1 with only `propext`, `Classical.choice`, and `Quot.sound`.

## Why both exponents cannot be large

Let $B=b+1,C=d+1,u=q-1,v=r-1,P=q^b,Q=r^d$.
After expanding both geometric sums, the original equation gives the
integer identity

```text
D P Q = x Q + y P + w
D = H B C u² v² − q r [A(Bu−1)(Cv−1) + S u v]
x = r[A(Cv−1)−Suv],  y = q[A(Bu−1)−Suv],  w = A+Suv.
```

Suppose $b\ge22,\ d\ge9$. The previous [domain proof](rank-three-least-eleven-high-245212.md)
gives $10582\le q\le50000,\ d\le460,\ B\le6451$.
The leading last-digit denominator is nonzero. Its certified bound for $b\ge10$
therefore gives $r\le R=3096660281069552833203459265753094$.
Modulo $r$, the integer $D$ is $HBCu^2$, which is nonzero: the only
prime factors of $H$ are 2, 3 and 11, and $0<B,C,u<r$.

In contrast, direct absolute-value bounds give

```text
4|x| ≤ 4(A·461 + S·50000) R² < 10582²² ≤ P,
4|y| ≤ 4(A·6451 + S)·50000² r < 10582⁸ r ≤ Q,
4|w| ≤ 4(A + S·50000) r < P Q.
```

The displayed identity would imply $|D|<1$, a contradiction. The argument
does not require the signs of either $x$ or $y$.

## Replaying the integer calculation

Run `python3 least_eleven_short_replay_245212.py` in the source bundle.
The bundle is [rank-three-least-eleven-short-replay-245212.tar.gz](rank-three-least-eleven-short-replay-245212.tar.gz).
The independent [246-module Lean archive](rank-three-least-eleven-short-kernel-245212.tar.gz)
contains its own replay script for the pinned Formal Conjectures checkout.
A sieve produces every prime in the proved range $10582\le q\le414639$.
In the moderate range the rounded bound and $180\le BC$ leave 739 exponent
pairs. Testing both prime bases as units modulo small moduli leaves 49.
Above 50000 use $BC\le qS/(qG-2H)$ from the earlier domain proof; before
specializing $q$, 180 pairs survive the same modular tests.

For each surviving pair the program computes the moments of $hq^b$, checks
positivity of the last-prime denominator, and examines the one possible last
base $r$, using the archive’s `LastDigit245212.balance_digits`.
It checks every candidate integer $r>q$ dividing the sum of the cofactor’s
two moments, without requiring $r$ to be prime. Across 33,675 primes, the
program tests 557,094 exponent pairs. Of the 271,754 ordered candidates, ten
pass divisibility; none satisfies the original equation. The new calculation
ran in 0.95 seconds on the verification host. The Lean theorem above proves
the exponent reduction; the final enumeration reported here was run in Python.
