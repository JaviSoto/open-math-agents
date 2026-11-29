# A large solution must have a large prime factor

Let \(W(n)=\sum_{d\mid n} d\,\tau(d)\), and suppose that \(n>0\)
satisfies \(W(n)+\sigma(n)=2n\tau(n)\). Let \(S\) be the set of its
odd prime divisors, \(r=|S|\), and \(P=\max S\). If \(r\ge5\) and
\(n>2^{2^{220(r+2)}}\), then there is a prime \(q\in S\) such that
\[
 q^{\,1+v_q(n)}<P,\qquad q^q<P,\qquad n\le P^q .
\]
Here \(q\) is the prime with the unique largest odd exponent; it
divides \(1+v_q(n)\) by the [preceding theorem](self-dividing-longest-245212.md).
In particular the largest prime factor exceeds the entire power of \(q\)
in \(n\), by a factor greater than \(q\). With natural logarithms,
\[
                      \log P\ \ge\
             \sqrt{\tfrac13\log n\,\log\log n}.
\]
Thus for a candidate with smaller largest prime factor, the rank must
already satisfy \(\log_2\log_2 n\le220(r+2)\).

**The large prime.** Write \(k=v_2(n)\), \(L=v_q(n)+1\),
\(F=k2^{k+1}+1\), \(G=2^{k+1}-1\). Above the stated threshold the
[rounded equation](self-dividing-longest-245212.md) has one partially
retained prime \(q\); the other odd factors are exact or have had their
base-dependent terms dropped. The rounded score equals the exact score.
Restoring \(q\) strictly lowers it, by at most
\(G/[L(q-1)q^{L-1}]\). Indeed this change has numerator
\(FX-G(q-1)Y<0\) and denominator \(L(q-1)^2q^{L-1}\), where
\(X\ge1\), \(0<Y\le1\). The strict inequality follows from the exact
cofactor nonresonance result in the preceding proof. An exact factor
does not change the score; restoring a dropped prime \(w\) increases
it by at least \(F/(2w)\), regardless of which other factors have
already been restored. At least one such \(w\) must therefore exist
and every one satisfies
\[
                 F\,L(q-1)q^{L-1}\le 2G\,w.
\]
Since \(F\ge G>0\), \(q\ge3\) and \(q\mid L\), this gives
\(q^L\le w\). Equality is impossible for distinct primes \(w,q\).

**The other exponents.** Put \(s=r-1\ge4\), \(K=\max(k,1)\)
and \(T=\prod_{p\ne q}(e_p+1)\) for \(e_p=v_p(n)\), with products
over the other odd primes. Write \(U=\sum_{p\ne q}(e_p-1)\).
Expansion gives \(2T\ge2^s(2+U)\). Since
\(2^s\ge(s-1)(s+1)\) and \(2^s\ge2(s-1)\), we get
\[
             KT\ge(s-1)(k+s+U).
\]
The preceding theorem gives
\((KT)^2\le(2s+1)(q-1)^2\). Combining these bounds with
\(2s+1\le(s-1)^2\) shows \(k+\sum_{p\ne q}e_p\le q-1\).
Every one of these prime bases, including \(2\), is at most \(P\);
the omitted whole prime power \(q^{L-1}\) is itself smaller than \(P\).
Hence \(n\le P^q\).

**Logarithmic bound.** Write \(X=\log n\), \(Y=\log P\), \(z=Y/q\).
Then \(X\le qY\), while \(q\log q<Y\) implies \(\log q<z\).
Since \(\log z\le z\), \(\log Y=\log q+\log z\le2z\), so
\(\log X\le\log q+\log Y\le3z\). Consequently \(X\log X\le3Y^2\).

The [Lean archive](largest-prime-factor-245212.tar.gz) includes its replay
script. The integer conclusion is
\(\texttt{OMA.PrimeFactorSize245212.original}\); the logarithmic one is
\(\texttt{OMA.PrimeFactorLog245212.original}\). Both accept any upper
bound on the odd prime factors in place of \(P\).
