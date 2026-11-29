# A logarithmic saving in the step and exponent of a possible collision

Keep the notation and original-input assumptions of the [prime-power obstruction](positive-power-obstructions-261878.md): $m\ge2$, the step is $u$, the later endpoint is $t$, and the longer uncancelled block has length $\ell>u$. Write $C=1.25506$. Every collision satisfies

$$
u\log^2(u+1)<(2C)^2t,
\qquad
m=O(t/\log t).
$$

For even $m$ both estimates improve:

$$
u^2\log^3(u+1)<2(3C)^3t,
\qquad
m=O\!\left(\sqrt{t/\log t}\right).
$$

These are uniform over all coprime progressions. They concern necessary conditions, not existence of a collision. This note is a mathematical consequence of the companion proof and two published inequalities; the logarithmic refinements are not included in its Lean theorem.

**Proof.** Let $L$ be the least common multiple of the later uncancelled block, $Y=ut$, and take $(r,X)=(2,\sqrt Y)$ for arbitrary exponents, or $(3,(2Y)^{1/3})$ for even exponents. The large-prime argument gives $\ell<X$. Moreover **every** prime divisor $p$ of $L$ satisfies $p\le X$: this is immediate for $p\le\ell$, while any $p>\ell$ is isolated, so $p^2<Y$, and $p^3<2Y$ in the even case. Each prime power appearing in $L$ divides some denominator at most $Y$. Therefore

$$
\log L\le\pi(X)\log Y<r C X,
$$

using $Y\le X^r$ and [Rosser–Schoenfeld, *Approximate formulas for some functions of prime numbers*, (3.6)](https://doi.org/10.1215/ijm/1255631807), which gives $\pi(x)<Cx/\log x$ for $x>1$.

If the first remaining denominator is $a$, then $a\ge u+1$ because its index exceeds the earlier positive index. The denominators form a primitive progression. By [Hong and Feng, *Lower bounds for the least common multiple of finite arithmetic progressions*, Theorem 2.3](https://www.numdam.org/item/CRMATH_2006__343_11-12_695_0.pdf), $L\ge a(u+1)^{\ell-1}\ge(u+1)^\ell$. Combining the two estimates yields the stronger **length bound**

$$
\ell\log(u+1)<rCX.
$$

Substitute $u<\ell$, take the $r$th power and divide by $u$. This gives the two stated step bounds. For arbitrary $m$, if $u\le\sqrt t$ then $m<2\sqrt{ut}\le2t^{3/4}$ by the companion theorem. Otherwise $\log(u+1)>\tfrac12\log t$, giving $u=O(t/\log^2t)$ and $m=O(t/\log t)$. For even $m$, if $u\le t^{1/3}$ then $m^3<54ut\le54t^{4/3}$. Otherwise $\log(u+1)>\tfrac13\log t$, giving $u=O(\sqrt t/(\log t)^{3/2})$ and the claimed exponent bound. The small-step branches satisfy the respective big-O estimates as $t$ tends to infinity.

**A route avoiding the progression-prime theorem for large steps.** The test $\ell<X$ itself can be obtained without Shorey–Tijdeman when $u\ge12$ for $r=2$, or $u\ge43$ for $r=3$. If $\ell\ge X$, no prime greater than $\ell$ can divide the later block: the isolation and prime-power argument would give $p<X$. All prime powers in $L$ are at most $Y\le X^r\le\ell^r$. The two cited estimates now give $\ell\log(u+1)\le\log L<rC\ell$. This contradicts $\log 13>2C$ or $\log 44>3C$, respectively. In particular the [all-endpoints square proof](positive-square-261878.md) for steps $u\ge43$ needs no deep theorem on the largest prime factor of an arithmetic progression: the cubic width suffices for its high-endpoint proof, and the small-endpoint obstruction tests its own divisor. This replaces one ingredient in that proof; it does not purport to prove Shorey–Tijdeman itself.
