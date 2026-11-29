# An abundant divisor built from small prime powers

Suppose \(n>0\) satisfies \(A245212(n)=\sigma(n)\) and is not a power of
two. Let \(r=\omega(n)\) count all distinct prime divisors and let
\(L=1+\max_{p\mid n}v_p(n)\). Set \(H=8rL\). Then
\[
        g=\gcd(n,\operatorname{lcm}(1,2,\ldots,H))
        \quad\text{is abundant},\qquad g\le H^r.
\]
Thus all primes larger than \(H\) may be removed **simultaneously**.
For each smaller prime retain only the largest prime power that divides
\(n\) and does not exceed \(H\). This works at every input size. The
earlier [small abundant core](small-abundant-core-245212.md) gives
additional arithmetic relations for a different choice of divisor at
large heights.

**Why the clipping works.** For any positive \(n,H\), writing
\(I(n)=\sigma(n)/n\), the same gcd satisfies
\[
                         I(g)\ge(1-r/H)I(n).
\]
Indeed, when \(p^e\parallel n\) is clipped, its new exponent is
\(j=\lfloor\log_p H\rfloor<e\). The ratio of its two local abundancy
indices is
\[
\frac{I(p^j)}{I(p^e)}=
\frac{1-p^{-(j+1)}}{1-p^{-(e+1)}}\ge 1-\frac1H,
\]
since \(p^{j+1}>H\); unchanged factors have ratio 1. Multiplication and
Bernoulli's inequality give the estimate. Each prime power retained in
\(g\) is at most \(H\), proving the claimed height bound.

At a non-dyadic equality [there are at least three distinct primes](primitive-abundant-245212.md);
the [divisor-excess bounds](abundant-balance-245212.md) give
\[
                         2+\frac1{2L}< I(n)<4 .
\]
With \(H=8rL\) the loss is less than \(4r/H=1/(2L)\), so \(I(g)>2\).
In particular, \(n\le[8r(1+\lfloor\log_2 n\rfloor)]^r\) or \(n\) has
an abundant **proper** divisor no larger than that quantity. The first
alternative is needed because \(g\) can equal \(n\).

**How the exponents constrain the divisors.** Let \(B\) be the number
of abundant proper divisors. Every \(d\mid n/g\) gives a different
abundant divisor \(gd\mid n\). Consequently
\[
 \tau(n/g)\le B+1,\qquad
 v_p(n)\le B+\lfloor\log_p H\rfloor\quad(p\mid n),\qquad
 \tau(n)\le (1+\lfloor\log_2 H\rfloor)^r(B+1).
\]
For the valuation bound, the powers of \(p\) through \(p^{v_p(n/g)}\)
all divide \(n/g\). The divisor-count bound follows by multiplying
\(v_p(n)+1\le(v_p(g)+1)(v_p(n/g)+1)\) over the prime support.
Thus an exponent \(e\) on a large prime directly requires at least
\(e-\lfloor\log_p H\rfloor\) abundant proper divisors.

The [Lean source archive](clipped-abundant-core-245212.tar.gz) checks
\(\texttt{OMA.ClippedAbundantCore245212.relative}\) (all positive
\(n,H\)), \(\texttt{OMA.ClippedAbundantCore245212.original}\) (abundance
from the original equation), and
\(\texttt{OMA.ClippedAbundantCount245212.original}\) (the three
divisor and exponent bounds).
