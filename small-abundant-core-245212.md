# The small abundant divisor and the factorization across the gap

Suppose \(n>2^{2^{220(r+2)}}\) satisfies the [A245212 equation](https://oeis.org/A245212),
where \(r\ge5\) is its number of distinct odd prime factors. Let \(q\)
be the odd prime with the longest exponent \(e=v_q(n)\); put \(L=e+1\).
Then there is a factorization
\[
 n=hq^e m,\quad m>1,\quad
 h<2^e,\quad h\le(2L)^{\,2^{32(r+2)}},\quad
 w>q^L\quad\text{for every prime }w\mid m.
\]
In particular \(h\) and \(m\) are determined by \(n,q\): after removing
the entire \(q\)-power, take the prime factors below and above \(q^L\).
No prime factor of \(n\), other than \(q\) itself, can be in
\([2^e,q^L]\). The small proper divisor \(h\) is abundant:
\(\sigma(h)>2h\). Also
\[
   (\sigma(n)-2n)q>2n,\qquad
   (\sigma(n)-2n)\log n>n\log\log n.
\]
All logarithms in the latter bound are natural.

**Finite reconstruction from \(h\).** Write \(A=W(h)\), \(S=\sigma(h)\),
\(H=2h\tau(h)\), \(u=q-1\), \(g=\gcd(u,A)\), \(E=uH-qA\). Then
\[
 A<H<A+S,\qquad u(H-A)<A+S,\qquad E>0.
\]
In particular \(q\) has a finite search interval known from \(h\)
alone. For each candidate prime \(q\), let \(d\) range over the positive
divisors of \(S\) for which
\[
  J=\frac{d-A/g}{(u/g)E}
\]
is a positive integer. The actual \(L\) and the divisor count of the
entire group of large primes must occur in this explicit list:
\[
                       L=qJ,\qquad \tau(m)=(u/g)(S/d).
\]
This reconstructs two parameters of the tail; it does not assert every
candidate divisor gives a solution or determine the individual large primes.

**Proof.** The [one-prime rounding argument](self-dividing-longest-245212.md)
keeps \(q\) in the partial mode and divides the other odd prime powers
between an exact product (included in \(h\), along with \(2^{v_2(n)}\))
and the omitted bases (forming \(m\)). Keeping the product-size estimate
in this construction gives \(h<2^e\) and \(h\le(2L)^{2^{32(r+2)}}\).
In detail the cost, including the power of two, is at most
\(2^{32\,s^3(1+\lfloor\log_2L\rfloor)}\) for \(s=2^{8(r+1)}\).
Since \(32s^3+2\le2^{32(r+2)}\), this gives the polynomial bound.
If the cost reached \(2^e\), the logarithm inequality in the rounding
argument would imply \(L\le2^{80(r+2)}\), excluded by the height assumption.
The [prime-gap inequality](largest-prime-factor-245212.md) proves \(m>1\)
and \(w>q^L\) for every omitted base \(w\).

The rounding sign gives \(C A<u S\), where \(C=\tau(m)\).
The rounded identity and \(q\mid L\) give the integer equation
\[
                 uJC E+C A=uS,\qquad J=L/q\ge1.
\]
The strict sign gives \(E>0\). It follows that \(H>A\) and
\(E<S\), whence \(u(H-A)=E+A<A+S\).
If \(H-A\ge S\), then \(E\ge uS-A\ge uS-CA=uJCE\), impossible as \(u\ge2\).
Thus \(A+S>H\), which [implies abundance](abundant-balance-245212.md).
Since \(u\mid CA\), write \(C=(u/g)t\) with \(t>0\). Substitution gives
\(S=t[A/g+J(u/g)E]\), proving the divisor-pair rule.

Finally \(q\nmid h\), since \(q^e\) already accounts for its exact
valuation in \(n\). Thus \(hq\) has abundancy at least
\((\sigma(h)/h)(1+1/q)>2(1+1/q)\); abundancy cannot decrease on
passing to a multiple. The [large-prime bound](largest-prime-factor-245212.md)
also gives \(q^q<n\). With \(z=\log n/q>\log q\), we have
\(\log\log n=\log q+\log z<2z\). Combining these proves the excess
estimates.

The [Lean source archive](small-abundant-core-245212.tar.gz) proves
\(\texttt{OMA.SmallAbundantCore245212.original}\) and
\(\texttt{.logarithmic}\), including the factor-pair condition in
\(\texttt{OMA.CoreSplitInteger245212.Core}\).
