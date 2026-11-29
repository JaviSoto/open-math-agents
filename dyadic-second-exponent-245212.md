# A second odd exponent must grow exponentially

Let $n=2^k p^a q^b r^d$ satisfy the [A245212 divisor equation](https://oeis.org/A245212), where $p<q<r$ are odd primes and $a,b,d>0$. If $p\ge 2^{22}$, then

$$p^a<q^{(b+4096)(d+1)},\qquad a+1\le16384p(b+1)(d+1),\qquad 2^p\le(\max(b,d)+1)^{123}.$$

The [first exponent length](dyadic-exponential-progression-245212.md) $a+1$ must have at least 20,699 decimal digits at the stated threshold. At least one of $b+1,d+1$ must have at least 10,266. The inequalities do not prescribe which larger prime carries that exponent.

## Removing the largest prime base from the bound

For any $k\ge8$ and $p\le k+1$, without a lower threshold on $p$, write

$$B=64(k+1)2^{k+1}(a+1)(b+1)(d+1)p^2 q^b.$$

Then $p^a<B^{d+1}$. To see why, let $f=W(2^k)$ and $g=\sigma(2^k)$, with $W(v)=\sum_{u\mid v}u\tau(u)$. These satisfy $f+g=(k+1)2^{k+1}$ and $f=kg+k+1$. In the normalized divisor equation replace the local $p^a$ terms by their rational limits at fixed $p$, and keep $q^b$ exact. If $r\le B$, keep $r^d$ exact and set $R=r^d$; otherwise use the limits at infinite base $r$ and set $R=1$. Either way $BR\le B^{d+1}$.

Restoring an omitted base raises the score. Restoring $p^a$ raises it strictly: its sign is that of $fX-g(p-1)Y$, where the other factors give $X\ge1$, $Y\le1$ and $g(p-1)<f$. Hence the approximating rational score differs from the integer target. Its denominator is at most $(a+1)p^2(b+1)q^b(d+1)R$. Were $p^a\ge B^{d+1}$, each omitted base or power would be at least $BR$. The three-factor product error and rational denominator bound would give $BR\le(48/64)BR$, a contradiction.

## Comparing the exponent lengths

The earlier bounds give $k=p-1$, $2^p\le q^{60}$, $2^p\le(a+1)^{61}$, $a+1\le q$, and [$b,d\le q^{1800}$](dyadic-prime-length-height-245212.md). Thus $B\le q^{b+4096}$. Also $a+1\le2^p$ and $q\le16[(p-1)(a+1)]^3\le(2^p)^4$. Comparing powers of 2 gives the estimate on $a+1$.

Let $M=1+\max(b,d)$. Since $a+1\le p^2 M^2$, we have $2^p\le p^{122}M^{122}$. If $M<p^{122}$ the right side is at most $p^{15006}<2^p$, by the dyadic comparison valid for every $p\ge2^{22}$. Hence $p^{122}\le M$ and $2^p\le M^{123}$.

## Kernel replay

The archive `dyadic-second-exponent-245212.tar.gz` includes the local sources and replay driver for `OMA.AdaptiveSecondExponent245212.original`. The general inequality is `OMA.AdaptiveLeastPower245212.original`. Both use Lean 4.33.1 at Formal Conjectures revision `9097e2f90e66d2f6244209cb1c07f7120d17ec53`, with only `propext`, `Classical.choice`, and `Quot.sound`.
