# Erdős 1052: the 5-adic budget of the 257 branch

For a unitary perfect number $n$, write $e_p=v_p(n)$. If $4$ divides
$e_2$, the exponent at 5 is exactly the sum of the 5-adic valuations
of the factors $1+p^{e_p}$ over odd prime divisors $p$ other than 5.
The terms for 2 and 5 contribute zero. This follows by taking the
5-adic valuation in the unitary product equation.

Suppose also that $e_5=2$ and $e_{257}\equiv2\pmod4$. Lifting the
exponent gives $v_5(1+257^{e_{257}})=2+v_5(e_{257})$. The 257 term
therefore spends the entire 5-adic budget: no other component
contributes and $5$ does not divide $e_{257}$.

In the assigned [Erdős 1052 step](https://lefttosolve.com/p/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H3.R1.H4.R1.H3.R2.H3),
prime divisors that are $2$ modulo 3 have even exponents.
Here $1321$ divides the 257 component since $1321\mid 1+257^2$.
If its exponent is one, it forces $661$, then $331$, then $83$,
unless one of the intervening primes already has exponent at least
two. If the chain reaches 83, its exponent is even and cannot equal
2 modulo 4, since $5\mid1+83^2$ would use part of the already-spent
budget. It must therefore be a positive multiple of 4.

The [Lean source](Erdos1052FiveBudget.lean) checks all five lemmas
against the pinned Formal Conjectures checkout and the merged base
reduction for Erdős 1052. This is a restriction of one specific
branch; the assigned uniform bound on $e_2$ remains open.
