# The divisor obtained by halving exponents is abundant

Suppose \(A245212(n)=\sigma(n)\) and \(r=\omega(n)\ge8\), where the
rank counts all distinct primes dividing \(n\). Put
\[
        J=\prod_{p^e\parallel n}p^{\lceil e/2\rceil},
        \qquad B=\#\{d\mid n:\ d<n,\ \sigma(d)>2d\}.
\]
Then \(\sigma(J)>2J\). In particular, if \(n\) is a square then its
integer square root must already be abundant. All multiples of \(J\)
among the divisors of \(n\) are abundant, giving the two bounds
\[
       \tau(n)\le 2^r(B+1),\qquad
       \tau(n)<16r(B+1)(B+2).
\]
Here \(J\) may equal \(n\) if \(n\) is squarefree; the earlier
[prime-pair bound](abundant-divisor-count-245212.md) gives useful
information in that case. All exponents and prime bases are unrestricted.

**The local estimate.** Let \(x=1/p\), \(S_j=\sum_{i=0}^j x^i\),
\(h=\lceil e/2\rceil\), and \(e\ge1\). Then
\[
 (e+1)S_h-\sum_{j=0}^e S_j\ \ge\ x/2.
 \tag{1}
\]
For \(e=1\) the difference is \(x\); for \(e=2\) it is \(x-x^2\),
and \(0<x\le1/2\). Increasing \(e\) by two increases \(h\) by one.
The change in the left side is
\((e+3)x^{h+1}-(S_{e+1}-S_h)-(S_{e+2}-S_h)\).
The subtracted tails have \(2e+3-2h\le e+3\) terms in total, each at most
\(x^{h+1}\). This proves (1) for every \(e\).

**Application to the equation.** Let \(I(d)=\sigma(d)/d\) and
\(\mu(n)=\sum_{d\mid n} I(d)/\tau(n)\). Both \(I\) and \(\mu\) are
multiplicative, and every local factor in either is at least 1.
Since \(I(p^j)=S_j\), inequality (1) shows that, for every \(p^e\parallel n\),
\[
                      I(J)\ge\mu(n)+\frac1{2p(e+1)}.
\]
Take the least prime \(p\mid n\): the totient argument in the
[prime-pair proof](abundant-divisor-count-245212.md) gives \(p\le2r\).
Also \(\tau(n)/(e+1)\ge 2^{r-1}\ge16r\), the last inequality holding
for \(r\ge8\). Thus the excess over \(\mu(n)\) is at least \(4/\tau(n)\).
At a solution \(\mu(n)=2-I(n)/\tau(n)\), and
[\(I(n)<4\)](abundant-balance-245212.md), so \(I(J)>2\).

Finally \(n/J\) has \(\prod_{p^e\parallel n}(\lfloor e/2\rfloor+1)\)
divisors. Each gives a different abundant multiple of \(J\) dividing \(n\),
and \(e+1\le 2(\lfloor e/2\rfloor+1)\). This gives the first counting
bound. The [earlier estimate](abundant-divisor-count-245212.md)
\(2^{r-1}<2r(4B+8)\) gives the second.

The [Lean source archive](half-exponent-abundance-245212.tar.gz)
contains \(\texttt{OMA.DivisorMidpoint245212.midpoint}\),
\(\texttt{OMA.DivisorCenter245212.original}\), and
\(\texttt{OMA.DivisorCenterCount245212.original}\), including the
original OEIS equality in the last two declarations.
