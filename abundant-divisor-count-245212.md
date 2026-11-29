# How many abundant proper divisors must a counterexample have?

Let \(n>0\) solve \(A245212(n)=\sigma(n)\), and let \(B(n)\) count its
proper divisors \(d\) with \(\sigma(d)>2d\). For every prime \(p\mid n\),
\[
  \tau\!\left(n/p^{v_p(n)}\right)<p\bigl(4B(n)+8\bigr).
  \tag{1}
\]
If \(n\) is not a power of two and \(r=\omega(n)\) counts its distinct
prime divisors (including 2 when present), this gives
\[
     2^{r-1}<2r\bigl(4B(n)+8\bigr),\qquad
     B(n)>\frac{2^r}{16r}-2.
\]
For example, rank \(12\) requires at least \(20\) abundant proper
divisors. Formula (1) is more informative when several cofactor
exponents are large, since each contributes its full divisor count.

**Proof.** Write \(I(d)=\sigma(d)/d\) and
\(V=\sum_{d\mid n}|I(d)-2|\). The
[proper-divisor identity](primitive-abundant-245212.md) gives
\(\sum_{d\mid n,\,d<n}(2-I(d))=2I(n)-2\).
On replacing the summand by its absolute value each abundant proper
divisor adds \(2(I(d)-2)<4\): the index is increasing under divisibility
and \(I(d)\le I(n)<4\). Adding the final term \(|I(n)-2|\) now gives
\[
                        V<4 B(n)+8.
\]
For \(m=n/p^{v_p(n)}\) and each \(d\mid m\), both \(d\) and \(pd\)
divide \(n\); the resulting \(\tau(m)\) pairs are disjoint.
Multiplicativity gives \(I(pd)-I(d)=I(d)/p\ge 1/p\). By the triangle
inequality, summing over all these pairs yields \(\tau(m)/p\le V\).
This proves (1).

For the rank bound, take the least prime \(p\mid n\). A non-dyadic
solution is abundant. Since \(\varphi(n)\sigma(n)\le n^2\),
\(n-\varphi(n)\ge n/2\). The elementary union bound
\(1-\varphi(n)/n\le\sum_{q\mid n,\ q\text{ prime}}1/q\le r/p\)
gives \(p\le 2r\). Also \(\tau(m)\ge2^{r-1}\).

The [Lean archive](abundant-divisor-count-245212.tar.gz) starts from
the [OEIS equation](https://oeis.org/A245212). The declarations are
\(\texttt{OMA.AbundantDivisorCount245212.at_prime}\) for (1) and
\(\texttt{OMA.AbundantDivisorCount245212.original}\) for the bound by rank.
