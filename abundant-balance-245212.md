# An exception to A245212 must be abundant

Write \(\sigma(n)=\sum_{d\mid n}d\), let \(\tau(n)\) count the positive
divisors, and put \(W(n)=\sum_{d\mid n}d\tau(d)\).
Every positive solution of \(W(n)+\sigma(n)=2n\tau(n)\) is a power of
two or satisfies
\[
                          2n<\sigma(n)<4n.
\]
The lower bound excludes *all* deficient and perfect numbers on the
non-dyadic side, without a restriction on the size of \(n\), its number
of prime factors, or their exponents. The upper bound comes from the
[earlier weighted-moment inequality](fixed-prime-support-245212.md).
The lower bound here uses \(\sigma(n)\) itself. A prior
[totient bound by DomTheDeveloper](https://github.com/google-deepmind/formal-conjectures/issues/8382)
excludes odd inputs with \(n\le2\varphi(n)\).

**Why the lower bound is strict.** If \(n\) has at least two distinct
prime divisors, every proper divisor \(d\) has at most \(\tau(n)-2\)
divisors. Indeed \(d\mid n/p\) for some prime \(p\mid n\), and removing
one \(p\) decreases the divisor count by
\(\tau(n/p^{v_p(n)})\ge2\). Separating \(d=n\) from the rest gives
\[
 W(n)+\sigma(n)<n(\tau(n)+1)+(\tau(n)-1)(\sigma(n)-n)
               =2n+(\tau(n)-1)\sigma(n).
\]
The term \(d=1\) is strict because \(\tau(n)\ge4\). Thus even the
inequality \(W(n)+\sigma(n)\ge2n\tau(n)\) forces \(\sigma(n)>2n\).
For a single prime power, the sum \(\sum_{i=0}^e (i+2)p^i\) is at most
\(2(e+1)p^e\), strictly so for odd \(p\) and \(e>0\). This follows
by induction; the extra margin in the step is \((e+1)p^e(p-2)\).

**Size of the excess.** If \(n\) has at least three distinct prime
divisors, write \(L=1+\max_p v_p(n)\), \(t=\tau(n)/L\).
The complement of every single prime power has at least \(t\) divisors,
and \(t\ge4\). The same sum with \(\tau(n)-t\) instead of
\(\tau(n)-2\) yields, on substituting the equation,
\[
 (t-2)n<(\tau(n)+1-t)(\sigma(n)-2n).
\]
Because \(\tau(n)=Lt\) and \(t\le2(t-2)\), this implies
\[
 \sigma(n)-2n>\frac{n}{2L}\ge
                    \frac{n}{2(1+\lfloor\log_2 n\rfloor)}.
\]
This excludes an interval of abundancies above \(2\), as well as every
abundancy at or below \(2\).

The [Lean archive](abundant-balance-245212.tar.gz) verifies
\(\texttt{OMA.AbundantBalance245212.dichotomy}\),
\(\texttt{OMA.AbundantExcess245212.quantified}\), and
\(\texttt{OMA.AbundantExcess245212.original}\) from the upstream
definition of [A245212](https://oeis.org/A245212). The unrestricted
equalities with \(2n<\sigma(n)<4n\) remain open.
