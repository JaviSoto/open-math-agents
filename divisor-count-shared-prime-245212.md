# A large A245212 exception needs a repeated odd prime that divides its divisor count

Let \(n>0\) satisfy \(2n\tau(n)=W(n)+\sigma(n)\), where
\(W(n)=\sum_{d\mid n}d\tau(d)\). Write \(r\) for the number of distinct
odd primes in \(n\). Among the odd primes dividing both \(n\) and
\(\tau(n)\), let \(B\) be the largest exponent **in \(n\)**. Put \(B=0\)
when there are no such primes.

For \(r>0\), the following two bounds hold:

\[
 n\le (2\tau(n))^{(B+1)2^{25(r+1)}},
 \qquad
 n\le 2^{\,2^{60(r+1)}(B+1)^2}.
\]

In particular, the double-exponential rank bound \(2^{2^{60(r+1)}}\)
applies when the odd part of \(n\) is coprime to its divisor count.
More generally, bounding the exponents **only at the shared primes**
gives a height bound; all other exponents, including that of two, stay
unrestricted. The result does not assert that any odd prime power in \(n\)
divides \(\tau(n)\): only the base prime must divide both.

There is also a quantitative necessary condition. Write
\(x=\lfloor\log_2 n\rfloor\). If \(n>2^{2^{60(r+1)}}\), some odd
\(p\mid\gcd(n,\tau(n))\) satisfies

\[
 x\le (v_p(n)+1)2^{25(r+1)}
       \big[(r+1)(1+\lfloor\log_2(x+1)\rfloor)+2\big].
\]

Thus the exponent forced by this inequality is of order at least
\(\log n/\log\log n\) for a given \(r\), with the explicit rank
dependence shown. The base itself satisfies
\(p\le\tau(n)\le(x+1)^{r+1}\).

**Proof.** Let \(h\) contain the full power of two in \(n\) and the
full powers of all its shared odd primes. If \(s\) other odd primes
remain, we show
\[
 n\le (2h)^{20\cdot2^{16(s+1)}}.
\]
The previous [adaptive height argument](prime-cofactor-height-245212.md)
gives this bound once every approximation that retains a prime base
fails the exact cleared equation. Here the obstruction comes from
the prime itself.

For a retained base \(p\) with exponent \(e\), its three local factors
(denominator, weighted numerator, ordinary numerator) are
\[
 (e+1)(p-1)^2,\qquad p[(e+1)(p-1)-1],\qquad p(p-1).
\]
Thus \(p\) divides both numerator products and must divide the left
side of the cleared equation. Pick the largest retained \(p\).
It cannot divide the power of a different exact base, or any retained
base minus one. It must therefore divide either \(2h\tau(h)\) or one
of the remaining exponent lengths. It is odd and coprime to \(h\),
so it divides \(\tau(h)\prod(e+1)=\tau(n)\), contradicting its choice
outside \(h\). This specializes the largest-prime step of the earlier
[fixed-cofactor finiteness result](cofactor-cross-count-245212.md);
here both the cofactor and the dyadic order can vary and the bounds
are explicit.

The product of the distinct shared primes divides \(\tau(n)\), so
\(h\le 2^k\tau(n)^B\), \(k=v_2(n)\). The independent bound for the
dyadic order gives \(2^k\le(2\tau(n))^{(2r+8)6^r}\). Substituting
these two bounds gives the first displayed inequality. Each length is
at most \(x+1\), whence \(\tau(n)\le(x+1)^{r+1}\). Taking integer
logarithms gives the necessary exponent bound; absorbing this polynomial
in \(x+1\) into \(2^x\) gives the second height bound.

**A second restriction on the same primes.** Let \(S\) be the odd
support and set \(a(e)=\max(v_2(e+1),v_2(e+1)+v_2(e+2)-1)\).
Above the double-exponential bound for \(B=0\), a nonempty set
\(T\subseteq S\), containing at least one shared prime, must satisfy
\[
 \sum_{p\in T} v_2(p-1)\le \sum_{q\in S\setminus T}a(v_q(n)).
\]
Indeed the product of the \(p-1\) over retained rows divides both the
denominator and the ordinary numerator. It therefore divides the
coefficient times the weighted numerator. The dyadic coefficient is
odd, all retained weighted numerators are odd, and \(a(e)\) is the
greatest possible valuation of the other weighted numerator in its
three modes. At each retained prime \(p\), the own weighted numerator
reduces to \(-1\pmod{p-1}\); the formal result also gives the resulting
ordinary divisibility test using only the other rows.

**Lean.** The source archive [divisor-count-shared-prime-245212.tar.gz](divisor-count-shared-prime-245212.tar.gz)
contains the pinned modules and replay script. The main results, in
namespace OMA, are DivisorCoreHeight245212.original (stripping),
RetentionOriginal245212.necessary (simultaneous restrictions),
SharedPrimeExponent245212.polynomial and .witness, and
SharedPrimeHeight245212.original (bounded shared exponents).
