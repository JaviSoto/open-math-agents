# Erdős 1052: higher odd exponent layers have rigid prime residues

Suppose $n$ is unitary perfect, its only repeated odd prime is 3 with
$v_3(n)=5$, and $a=v_2(n)$ is odd. Take a factorization $a=bt$, where $b\ge3$
and $3\nmid t$, and put

$$Q=\frac{2^a+1}{2^b+1}.$$

Call an odd prime other than 3 *exceptional* here if it is $2\pmod3$ or
$3\pmod8$. If $2^b+1$ has at least $3-v_3(a)$ distinct exceptional prime
divisors, then **every prime divisor of $Q$ is $1\pmod8$**. More precisely:

* If $t\equiv1\pmod3$, every prime divisor of $Q$ is $1\pmod{24}$.
* If $t\equiv2\pmod3$, exactly one prime divisor of $Q$ is $17\pmod{24}$;
  the others are $1\pmod{24}$.

For the [one-three branch](erdos1052-one-three.md), $a=3r^e$ and we can take
$b=3r$. The two exceptional primes of orders $r$ and $3r$ satisfy the
hypothesis. Thus if $r\equiv1\pmod3$, all the primes introduced above order
$3r$ are $1\pmod{24}$. If $r\equiv2\pmod3$, the existing exponent bound gives
$e=1$ or 2. The first case has $Q=1$; in the second there is exactly one
prime $17\pmod{24}$ in $Q$.

For the [two-prime branch](erdos1052-prime-support.md) with $3\nmid a$, take
$b=rs$ and $t=a/(rs)$. The three exceptional primes of orders $r$, $s$ and
$rs$ satisfy the same hypothesis. This does not bound the number of primes
$1\pmod{24}$ in the quotient; the uniform bound asked for by LeftToSolve
remains open.

## Proof

Put $x=2^b$. Since $t$ is odd, $Q=\sum_{i=0}^{t-1}(-x)^i$. Thus $Q\equiv1\pmod8$
because $b\ge3$, and $Q\equiv t\pmod3$ because $b$ is odd. In particular no
prime divisor of $Q$ equals 2 or 3.

The original balance makes $2^a+1$ squarefree outside 3. Thus $Q$ is
squarefree and shares no primes with $2^b+1$. Each exceptional seed of
$2^a+1$ spends a distinct place out of $4-v_3(a)$ in the
[three-adic budget](erdos1052-all-odd-seeds.md). At most one of those places
is available for exceptional primes from $Q$. For all prime divisors $p$
of $Q$, the odd power of $-2$ equal to 1 modulo $p$ makes $-2$ a quadratic
residue, so $p\equiv1$ or $3\pmod8$. A nonexceptional prime is therefore
$1\pmod{24}$. If one exceptional prime occurs, the residue of the squarefree
product $Q$ is exactly its residue modulo 24. The stated residues follow
from the computed residues of $Q$ modulo 8 and 3.

[Erdos1052HigherLayers.lean](Erdos1052HigherLayers.lean) checks `split_residue`,
the one-three theorem `original`, and `two_base` at the exact balance.
Replay after `Erdos1052PrimeSupport` in the pinned Formal Conjectures project.
