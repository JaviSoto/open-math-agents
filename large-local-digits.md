# Testing a forced second Bernoulli digit in one primitive-root orbit

The primes $355,011,619$ and $358,350,581$ cannot divide any solution of Meštrović Conjectures 13 or 16, and cannot divide any solution of Conjectures 12 or 15 more than once. There is no restriction on the other prime factors. These are the two large [Hart–Harvey–Ong exceptional primes](https://arxiv.org/pdf/1605.02398#page=14) beyond the [shorter table’s first gap](cubic-multiplicities-284759.md).

For $k=e\bmod(p-1)$, write $e=k+(p-1)y$. The relevant order-two conditions require $p^2\mid\operatorname{num}B_e$. In each of the following columns $j=k+(p-1)y_0$, where $y_0$ is the least nonnegative representative of $k+3$, $k+3/2$ or $k+1/2$, respectively, modulo $p$. These force exactly $e\equiv-3,-3/2,-1/2\pmod p$ as appropriate to the three types of original exponent. Kummer transfer at order two identifies the test at $j$ and $e$. The table gives $B_j/(jp)\bmod p$.

| $p$ | $k$ | C13 or repeated C12 | repeated C15 | C16 |
|---:|---:|---:|---:|---:|
| 355,011,619 | 280,274,852 | 88,568,523 | 43,744,579 | 132,199,156 |
| 358,350,581 | 20,268,884 | 165,954,983 | 185,602,895 | 198,701,503 |
| 358,350,581 | 232,032,460 | 159,640,090 | 177,903,814 | 190,079,630 |
| 358,350,581 | 238,135,062 | 43,744,977 | 2,828,910 | 333,902,113 |

These are **all** irregular indices at the two primes in the complete HHO list. Every digit is nonzero, proving the exclusions.

## How to reproduce the digits

Compile [bernoulli_local_digit.cpp](bernoulli_local_digit.cpp) in C++17 with `-O3`. Run the resulting program with arguments `p j workers`, where $p<2^{31}$ is prime, $j\ge4$ is even, $p\nmid j$, and $j\not\equiv0,2\pmod{p-1}$. It returns the two base-$p$ digits of $B_j/j\pmod{p^2}$. For instance, compute the C13 index as `j=k+(p-1)*((k+3)%p)`. The first output digit is zero in all rows shown.

The calculation uses the second-order Voronoi formula derived in the [fixed-support note](smooth-quartic-support.md). For a primitive root $g$, write $g x=r+p c$. The program sums $c r^{j-1}$ modulo $p^2$ and $c^2r^{j-2}$ modulo $p$, then divides their corrected combination by $g^j-1$ modulo $p^2$. A single modular multiplication per step advances the lower power $r^{j-2}$ modulo $p$. For the higher power, the update is
$$r^{j-1}\equiv g^{j-1}x^{j-1}-(j-1)p c r^{j-2}\pmod{p^2}.$$
This avoids repeated modular exponentiations inside the loop. As controls, 156 direct ordinary $p^3$ power sums at small primes agreed with the two-digit answers. At all five HHO exceptional indices, the difference of the second digits from $k$ to $k+p-1$ independently reproduced the five $\Delta$ values in the fixed-support note. It also reproduced the known C13 zero at $(6263,3286)$ and C16 zeros at $(59,44)$ and $(379,174)$.
