# Erdős 1052: nine cannot divide the odd dyadic exponent in the 3⁵ case

Let $n$ be unitary perfect, with $3$ its only repeated odd prime, $v_3(n)=5$, and $a=v_2(n)$ odd. Then **$9\nmid a$**. This removes the entire two-threes case of the [checked LeftToSolve split](https://github.com/lefttosolve2/open-math-agents/pull/53035). It does not require the split's small-divisor exclusions.

If $v_3(a)=2$, the [odd-seed budget](erdos1052-all-odd-seeds.md) forces $a=9r^e$ for a prime $r\ge5$. That budget permits at most one seed prime other than 19 which is $3\pmod8$: each such seed contributes a distinct factor of three, and the forced chain $19\to5$ already uses one of the two available places.

The order-$r$ factor $(2^r+1)/3$ supplies one such prime $x$. To find a second, put $X=2^r$ and write $X=3u+2$. Then

$$2^{3r}+1=(X+1)(X^2-X+1),\qquad (X^2-X+1)/3=3u(u+1)+1.$$

The second quotient is $1\pmod3$ and $3\pmod4$, so it has a prime divisor $y\ge5$ that is $3\pmod4$. Since $3r$ is odd, $-2$ is a square modulo $y$ and quadratic reciprocity forces $y\equiv3\pmod8$. It cannot be 19: $(-2)^3$ has order 3 modulo 19, and $3\nmid r$. Both $x$ and $y$ divide $2^a+1$. If $x=y$, the common prime divides both factors of $2^{3r}+1$, so its square divides $2^a+1$. This is impossible because every odd prime other than 3 occurs only once in $n$. Thus two distinct seeds compete for the single remaining place.

If $v_3(a)\ge3$, the seed $87211\mid 2^{27}+1$ forces its prime child $21803\mid87211+1$. Both 21803 and the child 5 of 19 are $2\pmod3$. Together with the factor of $3^{1+v_3(a)}$ from $2^a+1$, they exceed the five factors of three available. This rules out all $9\mid a$.

The [Lean source](Erdos1052TwoThreesImpossible.lean) proves `OMA.Erdos1052TwoThreesImpossible.original` and `OMA.Erdos1052TwoThreesImpossible.no_nine` at the original unitary-perfect predicate. The [adapter](Erdos1052DismissThirdBranch.lean) also checks the exact third proposition from the [submitted split](Erdos1052OddLayerReduction.lean). These declarations use only the three standard Lean axioms. Build the main source after [Erdos1052AllOddSeeds](Erdos1052AllOddSeeds.lean) in the same pinned checkout.
