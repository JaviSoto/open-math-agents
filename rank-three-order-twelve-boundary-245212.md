# A shorter least-prime-13 branch at dyadic order twelve

If $n=2^{12}13^a q^b r^d$ satisfies the [OEIS A245212 divisor
equation](https://oeis.org/A245212), where $13<q<r$ are prime and $b,d>0$,
then **$a<1340$**. The earlier limit allowed $a<8192$; this excludes 6,852
of the 8,191 positive exponents. The smaller exponents are still open.
For $64\le a<1340$, Lean also gives $6(a+1)\le q\le51(a+1)$.

Let $h=2^{12}13^a$, $A=W(h)$, $H=2h\tau(h)$, $g=H-A$, and $T=a+1$.
The ratio $H/g$ is extremely close to a rational with two small
coefficients. Set $M=8192\cdot144T$ and $v=12(8192-T)+1$. The exact
identities are $144H=13M13^a$ and $144g+98305=13v13^a$. For $a\ge64$,
the perturbation is small enough to bound the two remaining exponent
lengths independently of $r$. There is no rational Euler resonance:
neither $q$ nor $r$ divides $M=2^{17}3^2T$, because $q\ge6T$ and $q>13$.
The [terminal-exponent proof](DyadicThirteenHeight245212.lean) obtains
$b,d\le2^{166}$ without a numerical cap on $r$.

The [physical-moment estimate](dyadic-rank-three-cutoff-245212.md) can
then be applied with $J=3$. The initial bound $q\le2^{52}$ makes its
denominator budget at most $2^{482}$; raising to the twelfth power
contradicts $a\ge2048$. For the remaining range the exact divisor-count
inequality strengthens the prime bound to $q\le51T<2^{17}$. The new
budget is at most $2^{410}$, giving $13^a\le2^{4920}$. In contrast,
$13^{1340}=(13^{20})^{67}\ge2^{4958}$.

The [102-source archive](rank-three-order-twelve-boundary-245212.tar.gz)
includes the replay tool and the checked declarations. SHA-256:
`cd3efba4e0733d836227dbb3349fe835ab1fa58b8a1e5564f5d6e2e7dca314b6`.
The main declaration is `OMA.DyadicThirteenFinal245212.original`, at
the pinned Formal Conjectures revision `9097e2f90e66d2f6244209cb1c07f7120d17ec53`.
The proof uses only `propext`, `Classical.choice`, and `Quot.sound`.
