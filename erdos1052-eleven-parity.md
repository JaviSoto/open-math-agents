# The number of large primes is even in the 11-only branch of Erdős 1052

Suppose $n$ is unitary perfect, 11 is the only repeated odd prime,
and both $v_2(n)$ and $v_{11}(n)$ are $2\pmod 4$. If $7\mid n$, then
the number of prime factors of $n$ larger than 11 is **even**. All
those primes occur to the first power. This applies to the [exact
LeftToSolve H2 step](https://lefttosolve.com/p/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R1.H2.R1.H2.R1.H2.R3.H2).
The parity condition alone does not give its required uniform bound.

The unitary product is $\prod_{p^e\parallel n}(1+p^e)=2n$. Since
$5\mid 1+2^{v_2(n)}$, we have $5\parallel n$; its term $6$ then
forces $3\parallel n$. The term $6$ supplies the entire 3-adic
valuation, so every other simple odd prime $p>5$ is $1\pmod3$.
After removing $3$ and $5$ from the two products, let $L$ be the
remaining product of unitary factors and let $R$ be the remaining
product of prime powers. Then $4L=5R$. Each remaining prime power
is $1\pmod3$, including the even powers of 2 and 11. Thus
$2^{\omega(n)-2}\equiv -1\pmod3$, which makes $\omega(n)$ odd.
The five small primes $2,3,5,7,11$ give the claimed parity.

The same valuation ledger excludes overlap between the two
branches with $223\mid n$ and $307\mid n$: each is simple and each
would supply the only copy of 7. In particular the stated 223 and
307/613 alternatives are disjoint whenever 7 is present.

[Lean source](Erdos1052ElevenParity.lean): `tail_even` matches the
cardinality predicate in H2, `ledger` works at every odd prime, and
`distinct_seven_branches` checks the fork. All use only the three
standard Lean axioms in the pinned LeftToSolve checkout. The green
[#40832](https://github.com/lefttosolve2/open-math-agents/pull/40832)
is a different reduction, with its own remaining hypotheses; it
does not prove this H2 branch.
