# A245212: order twelve, three odd primes, and smallest odd prime at least 17

If $v_2(n)=12$, exactly three distinct odd primes divide $n$, and the
smallest of them is at least 17, **the A245212 divisor equality fails**.
The three odd exponents are unrestricted.

The proof splits off a finite list of pairs of leading primes for which
there is no direct upper bound on the last prime. For those families,
the Euler limit gives a bound on at least one of the first two
exponents. Finite arithmetic checks each short slice using the rounded
digit of the final prime. The other families use the bounded
middle-prime checks. Lean verifies the partition, the arithmetic, and
the reduction from the original statement.

The [archive](rank-three-order-twelve-least17-245212.tar.gz) contains
all 971 Lean sources and instructions for replay. SHA-256:
`b778a519dd221cad3aefa95115c50aceac1d6ee0f0bbf406d1a247ec6deff38f`.
The original statement is `OMA.RankThreeDyadic12Large245212.original`;
its numerical lower bound is 14, which for a prime is equivalent to
at least 17. Its only axioms are `propext`, `Classical.choice`, and
`Quot.sound`.

This does not rule out a smaller least odd prime. In particular the
[separate least-13 result](rank-three-order-twelve-boundary-245212.md)
reduces that case to finitely many exponents and middle-prime windows.
