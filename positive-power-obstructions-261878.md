# How large can the exponent in a harmonic-sum collision be?

In [Sun's A261878(ii)](https://oeis.org/A261878/internal), consider the sum of $1/(ui-v)^m$ over an interval of positive integers. Assume $0\le v<u$, $\gcd(u,v)=1$, and $m\ge2$. Use the original admissibility rule: if $u-v=1$, a block starting at index one must be a singleton. Suppose two different admissible intervals $[j,k],[c,t]$, with $j\le c$, have equal fractional parts.

Then the following necessary conditions hold:

$$
m^2<4ut.
$$

If $m$ is even, there are stronger bounds, **uniform in the exponent and the step**:

$$
t\ge128,\qquad
\ell^3<2ut,\qquad u^2<2t,\qquad
m^3<54ut,\qquad m^2<18t,
\quad \ell=t+1-\max(c,k+1).
$$

Thus every positive even exponent satisfies Sun's assertion through endpoint 127, without testing the exponents one at a time. At larger endpoints, any even-exponent counterexample has both step and exponent bounded by explicit multiples of $\sqrt t$. The [companion note](positive-square-261878.md) treats $m=2$ for all endpoints. [Wu and Qiu](https://arxiv.org/html/2506.18461v1) proved the exact-sum case at step one and exponent two. Here the exponent varies.

### The two denominators

The [exponent and length inequalities](positive-square-lean-261878.md) imply $m\le j$, $j<c$, and that the later block is longer than the earlier one by a positive multiple of $u$. Both sums lie strictly between zero and one. Cancel any overlap. The later remaining length is $\ell$, the earlier is $h\ge1$, and $u\mid\ell-h$, hence $u<\ell$. By the [Shorey–Tijdeman progression theorem](https://www.cambridge.org/core/books/abs/tribute-to-paul-erdos/on-the-greatest-prime-factor-of-an-arithmetical-progression/2F8DB146899798410F54D4351932649B), the later block contains a term divisible by an odd prime $p>\ell$ for $u>1$; the exceptional triple $(2,7,3)$ conflicts with $u<\ell$. For $u=1$, if the later block starts after $\ell$, apply Sylvester–Schur. Otherwise Bertrand supplies an odd prime above $t/2$ in that block; equal sums are already impossible because there is no other multiple.

As $p\nmid u$ and each block is shorter than $p$, there is at most one multiple per block. The earlier block must contain one too: clearing the other terms leaves a fraction with denominator prime to $p$. Write these two denominators as $x=da<z=db\le ut$, with $d=\gcd(x,z)$, $p\mid d$, $\gcd(a,b)=1$. Clearing the remaining denominators gives

$$p^m\mid b^m-a^m.$$

Both $a,b$ are prime to $p$. Since $0<b^m-a^m<b^m$, we have $p<b$ and $p^2<z$. For $m=2s$, the two factors of $(b^s-a^s)(b^s+a^s)$ cannot both be divisible by the odd prime $p$. Consequently $p^{2s}\le b^s+a^s\le(a+b)^s$, so $p^3\le d(a+b)=x+z<2ut$. This proves the cubic width bound. Since $u<\ell$, it also gives $u^2<2t$.

For $t<128$, the [square proof's finite prime certificate](positive-square-lean-261878.md) now works verbatim for every even exponent: it produces a prime divisor $p>\ell$ with $p^3\ge2ut$ whenever $\ell^3<2ut$, except for $u=1$, later block $[80,81]$, earlier singleton $[j,j]$. In that case the reduced denominator of $1/80^m+1/81^m$ is $80^m81^m$, so equality would require $81\mid j$, impossible for $0<j<80$. This last argument applies to every positive exponent.

### Lifting the exponent

Fermat gives $p\mid b^{p-1}-a^{p-1}$. Raise the congruence $b^m\equiv a^m\pmod{p^m}$ to the power $p-1$ and apply the standard odd-prime lifting-the-exponent identity to $b^{p-1},a^{p-1}$:

$$
m\le v_p(b^{p-1}-a^{p-1})+v_p(m),
\qquad p^m \le m(b^{p-1}-a^{p-1})<m b^{p-1}.
$$

Set $Y=ut$. We have $m\le j\le t\le Y$ and $b\le z\le Y$, hence $p^m<Y^p$. Whenever $3\le p\le B$ and $Y\le B^r$, this gives $m<rB$. Indeed $\log(B/p)\le B/p-1$ and $\log p\ge1$ imply $p\log B\le B\log p$. Take $B=\sqrt{ut}$ and $r=2$ for the first claim. For even $m$, use $B=(2ut)^{1/3}$ and $r=3$. Squaring the resulting inequality $m^3<54ut$ and inserting $u^2<2t$ yields $m^6<5832t^3$, or $m^2<18t$.

There is also a residue-sensitive bound. Put $g=\gcd(m,\varphi(p^m))$. The order of $a/b$ in $(\mathbb Z/p^m\mathbb Z)^\times$ divides $g$, so $p^m\mid b^g-a^g$. In particular $p^{m+g}<z^g$, and if $g=1$, then $p^{m+1}\le z-x$. These tests can rule out individual primes more strongly than the uniform bounds.

### Lean replay

The [source archive](positive-power-obstructions-261878.tar.gz) contains the interval proofs, the finite prime certificate generator, and a replay script. The precise original-input declarations are **OMA.PositiveExponentCap261878.original**, **OMA.PositiveEvenOriginal261878.collision** and **.through_127**; the order refinement is **OMA.PositivePowerOrder261878.pair_order**. For steps greater than one they use the explicitly named classical Shorey–Tijdeman assumption described in the [square packet](positive-square-lean-261878.md). The local prime lemmas and the consecutive-step results require no external mathematical premise. The root imports the immutable original definitions and the accepted [Sylvester–Schur proof by @senamakel](https://github.com/lefttosolve2/open-math-agents/pull/1476). Replay from the extracted folder:

~~~sh
python3 replay_harmonic_262136.py /path/to/formal-conjectures --target PositiveExponentCap261878 --jobs 3
~~~
