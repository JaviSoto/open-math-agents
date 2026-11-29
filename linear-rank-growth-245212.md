# A linear lower bound on the odd rank in the third iterated logarithm

Let \(\tau(n)\) count the positive divisors of \(n\), let \(\sigma(n)\)
be their sum, and put \(W(n)=\sum_{d\mid n}d\tau(d)\). Suppose
\(n>0\) satisfies the [A245212](https://oeis.org/A245212) equation
\(W(n)+\sigma(n)=2n\tau(n)\). If \(r\) is the number of distinct odd
primes dividing \(n\) and \(r\ge5\), then

\[
    n\le 2^{\,2^{\,2^{72(r+2)}}}.
\]

Consequently \(r\ge(\log_2\log_2\log_2 n)/72-2\). The [previous
bound](rank-uniform-integer-245212.md) had \(410(r+2)^2\) where this
one has \(72(r+2)\). The result holds for every dyadic order. Together
with finiteness at each of the four smaller positive odd ranks, it
applies to all sufficiently large solutions other than powers of two.
It leaves open whether any such solutions exist.

### A divisor estimate independent of the equation

For every positive integer \(h\), let \(s=\omega(h)\), \(M=h\tau(h)\).
For nonnegative integers \(U,V\), whenever \(R=UM-VW(h)>0\), we have

\[
 M\le R\,\big[4(s+1)2^s(V+1)\tau(h)\big]^{6^s}.
\]

To see why the exponent grows singly exponentially in \(s\), write
\(W(h)/M=\prod X(p,e)\) over \(p^e\parallel h\). The choices for one
factor are its exact value, its leading term after dropping the positive
correction
\(1/[(e+1)(p-1)^2p^e]\), or \(1\). Every approximation is from below.
Start a budget \(B=4(s+1)2^s(V+1)\tau(h)\). Each time a base \(p\) or
a power \(p^e\) is within the current budget, absorb it and multiply
the budget by \(p^2\) or \(p^e\), respectively. Thus each base cubes
the running budget at most once, and each power squares it at most
once; the final budget \(N\) is at most \(B^{6^s}\).

Keep a factor exact when its power was absorbed; keep its leading
term when only its base was absorbed; otherwise use \(1\). All omitted
scales exceed \(N\). The least restriction on denominators needed here
is a common one, \(d\): it is at most \(\tau(h)N/B\). Writing \(m\)
for the approximate weighted product including \(V\), and
\(x=VW(h)/M\), the product error satisfies
\(0\le x-m\le 2s2^sV/N\): telescope the \(s\) factors, each bounded
by \(2\). Since \(m\le x<U\), the positive integer \(d(U-m)\) is at
least \(1\). The budget gives \(2d(x-m)\le1\), so
\(1\le2d(U-x)\le B^{6^s}(U-x)\). This proves the estimate, including
\(s=0\) separately. If \(t\ge2\) bounds \(V\) and all the local
divisor counts \(e+1\), its right-hand factor is at most \(t^{d_s}\)
with \(d_s=4(s+1)6^s\).

### Applying the estimate to all odd ranks at least five

Write \(n=2^k\prod p_i^{e_i}\), \(L=1+\max e_i\),
\(F=2^{k+1}k+1\), and \(G=2^{k+1}-1\). Apply the adaptive selection to
the *physical* balance, now with initial budget
\(B_0=4(r+1)2^r(F+G)\prod_i(e_i+1)\).
The full approximate score must hit its integer target: a miss would
have size at least the reciprocal of its common denominator, strictly
more than the total error. Put \(A=B_0^{6^r}\). The product of all
prime powers kept exact is at most \(A\).

If \(L\le16\cdot140^2\) or \(2^{L-1}\le A\), no further geometry of
the score is needed. Otherwise the longest slot cannot be exact.
For \(k\ge8\), \(2^{k+1}\le F+G\le A<2^{L-1}\) implies \(k+1\le L\);
the cleared equation implies every retained base is at most \(L\).
For \(k<8\) the same conclusion follows from \(8(F+G)\le16\cdot140^2\).
The earlier restoration inequality at \(r\ge5\) now applies at **all**
dyadic orders. It forces the longest slot to be the sole retained base,
say \(q\). Write \(h\) for the dyadic power times the exactly kept odd
prime powers; then \(h\le 2^k A\) and \(\omega(h)\le r+1\).

Set \(H=2h\tau(h)\), \(\Delta=H-W(h)\), \(E=(q-1)H-qW(h)\).
The pole equation gives \(E,\Delta>0\), \(LE\le qH\), and
\(q\Delta=E+H\). Apply the divisor estimate first to \(\Delta\), then
to \(E\). More explicitly, take \(t=2+\lfloor\log_2 h\rfloor\),
\(d=d_{r+1}\), \(K=2t^d\). The first gap gives \(H\le K\Delta\).
If \(q\ge2K\), then \(q\Delta\le2E\), so \(L\le2K\). Otherwise
\(q\le t^{d+2}\); using \(t^{d+2}\) in the second gap gives
\(H\le2(t^{d+2})^dE\). In either case
\[
 L\le (2+\lfloor\log_2 h\rfloor)^{(d+2)(d+1)+1}.
\]

Finally let \(y=1+\lfloor\log_2 L\rfloor\), \(S=2^{8(r+1)}\), and
\(J=2^{32(r+2)}\). The prior dyadic bound
\(2^k\le[8(r+1)2^r(k+1)L^r]^{6^r}\) for \(k\ge8\) gives
\(k\le20S^2y\) (small \(k\) satisfies this immediately). Substitution
in the physical budget yields \(2^kA\le2^{32S^3y}\).
Both \(32S^3+2\) and \((d+2)(d+1)+1\) are at most \(J\), so all
three cases give \(L\le(Jy)^J\).
With \(x=y-1\), this implies \(2^x\le2^{J^2}(x+1)^J\), hence
\(x\le18J^2\) by the elementary absorption inequality
\(2^x\le2^a(x+1)^t\Rightarrow x\le16t^2+2a\).
Thus \(L\le2^{19J^2}\). The
[shared-prime height bound](divisor-count-shared-prime-245212.md)
gives \(n\le2^{\,2^{60(r+1)}L^2}\); inserting this \(L\) gives the
stated triple power.

**Lean.** The [source and replay script](linear-rank-growth-245212.tar.gz)
include \(\texttt{OMA.AdaptiveWeightInteger245212.original}\)
for the one-sided gap, \(\texttt{OMA.AdaptiveMixed245212.mixed}\)
for the pole, \(\texttt{OMA.LinearRankLength245212.length}\) for \(L\),
and \(\texttt{OMA.LinearRankInteger245212.original}\) and
\(\texttt{.iterated_log}\) for \(n\). The latter uses integer base-two
logarithms throughout; the real-logarithm inequality follows directly
from the height bound.
