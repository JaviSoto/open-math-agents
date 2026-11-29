# Erdős 1052: only one other prime in the dyadic exponent when three divides it once

Suppose $n$ is unitary perfect, 3 is its only repeated odd prime, $v_3(n)=5$, and $a=v_2(n)$ is odd. If $v_3(a)=1$, then **$a=3r^e$** for exactly one prime $r\ge5$ and a positive exponent $e$. If $r\equiv2\pmod3$, then $e\le2$.

For each prime $r\ge5$ dividing $a$, the two factors used in the [exclusion of nine](erdos1052-no-nine.md) give seed primes $3\pmod8$ of exact orders $r$ and $3r$ for $-2$. To verify the second order, neither $3$ nor $r$ can be a multiple of it. The first would force the seed to divide 9. The second would reuse a prime from the first factor, causing a square divisor of $2^a+1$. Since the order divides $3r$, this leaves just $3r$.

Every distinct exceptional seed needs a distinct prime component $2\pmod3$, either directly or through a child dividing the seed plus one. The budget allows at most three such components when $v_3(a)=1$. Two distinct primes other than three in $a$ would need four. If $r\equiv2\pmod3$ and $e\ge3$, the orders $r,r^2,r^3$ also yield three direct contributions, separate from the one for $3r$. Finally, $a=3$ alone is impossible: the forced components 61 and 31, together with $3^5+1$, require at least eight factors of two, while the balance gives only four.

The [Lean source](Erdos1052OneThree.lean) verifies `OMA.Erdos1052OneThree.original` at the original predicate, with the three standard axioms. Compile after [Erdos1052AllOddSeeds](Erdos1052AllOddSeeds.lean) and [Erdos1052TwoThreesImpossible](Erdos1052TwoThreesImpossible.lean). This restricts the second branch of [the LeftToSolve split](https://github.com/lefttosolve2/open-math-agents/pull/53035); it does not yet prove the uniform bound required by that branch.
