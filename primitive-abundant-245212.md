# A proper divisor with abundancy greater than two

Let \(I(n)=\sigma(n)/n\). For every positive integer satisfying
\(A245212(n)=\sigma(n)\), either \(n\) is a power of two or there is
a prime \(p\mid n\) for which
\[
                 I(n/p)>2+\frac{1}{6\tau(n)}.
\]
In particular the equation has no primitive abundant solution: even a
proper divisor obtained by removing a single prime factor is abundant.
This includes the convention that permits perfect proper divisors. There
is no lower bound on the input or upper bound on its number of prime factors.

Write \(W(n)=\sum_{d\mid n}d\tau(d)\). The original equation is
\(W(n)+\sigma(n)=2n\tau(n)\). Amiram Eldar noted the connection between
the companion sequence [A245214](https://oeis.org/A245214) and the
mean abundancy of the divisors in 2024. The identity behind it is
\[
  W(n)/n=\sum_{d\mid n} I(d).
\]
Indeed, both sides are \(\sum_{ab\mid n}1/a\) after reversing the
divisors in the first sum. At an equality in A245212 this gives
\[
        \sum_{d\mid n,\ d<n}(2-I(d))=2I(n)-2.                 \tag{1}
\]

Suppose \(n\) has three distinct prime divisors \(a<b<c\).
The four proper divisors \(1,a,b,c\) contribute at least
\(1+\tfrac12+\tfrac23+\tfrac45=\tfrac{89}{30}\) to the sum in (1).
Let \(x=1/(6\tau(n))\) and suppose every proper divisor has index
at most \(2+x\). The remaining \(\tau(n)-5\) terms are at least
\(-x\). On the other hand, \(I(n)\le(1+1/c)I(n/c)\le (6/5)(2+x)\):
write \(n=c^e m\) and compare the geometric sums for \(I(c^e)\) and
\(I(c^{e-1})\). Thus
\[
   \frac{89}{30} \le \frac{14}{5}+
           \left(\tau(n)-5+\frac{12}{5}\right)x
           <\frac{14}{5}+\tau(n)x=\frac{89}{30}.
\]
This proves the bound for some proper divisor \(d\). Choosing a
prime \(p\mid n/d\) gives \(d\mid n/p\), and \(I(d)\le I(n/p)\)
because the reciprocal divisors of \(d\) occur among those of \(n/p\).

For completeness, fewer than three distinct prime divisors give no
other solutions. A prime power has \(I(n)<2\), and for two distinct
odd primes the product of the two geometric sums is less than
\((3/2)(5/4)<2\); both cases are covered by the
[abundance obstruction](abundant-balance-245212.md). For \(n=2^a q^b\),
\(q\) odd, the extension-exponent uniqueness theorem applies with
cofactor \(2^a\). Exponent \(b=0\) already works, so no positive
exponent can work. These arguments do not use an enumeration.

The [Lean archive](primitive-abundant-245212.tar.gz) checks the equality
for the sum in (1) as \(\texttt{OMA.MeanAbundancy245212.debt}\), the
proper-divisor conclusion as \(\texttt{OMA.PrimitiveAbundant245212.original}\),
and the stated quantitative result as
\(\texttt{OMA.PrimitiveAbundant245212.neighbor}\).
