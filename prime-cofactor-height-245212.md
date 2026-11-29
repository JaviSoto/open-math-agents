# Detecting bounded prime-power components of A245212 with an odd prime

Write \(\tau(n)\) and \(\sigma(n)\) for the number and sum of the positive
divisors of \(n\), and \(W(n)=\sum_{d\mid n}d\tau(d)\). An A245212
solution is a positive integer satisfying \(2n\tau(n)=W(n)+\sigma(n)\).

**A test on the original integer.** Fix an odd prime \(\ell\). From a
solution \(n\), compute \(d=\max(v_\ell(W(n))-v_\ell(\sigma(n)),0)\).
Strip the whole power \(p^e\) of each odd prime satisfying

    ℓ ∤ (e+1)(e+2)    and    vℓ(p−1) > d.

If \(h\) is what remains and \(r\) is the number of stripped prime
bases, then

    n ≤ (2h)^[20 · 2^(16(r+1))].

In particular this can control components whose exponents are not
fourth-power multiples. For \(\ell=5\) the permitted exponents are
0, 1 and 2 modulo 5. For \(\ell=3\) they are precisely the multiples
of 3. If \(d=0\), the base condition just says \(p\equiv1\bmod\ell\).

One can sometimes strip more. Begin with any coprime decomposition
\(n=h\prod_i p_i^{e_i}\). Suppose every \(p_i\equiv1\bmod\ell\)
and \(\ell\nmid(e_i+1)(e_i+2)\). The same height bound holds if
**no nonempty subset** of the \(v_\ell(p_i-1)\) sums to
\(\max(v_\ell(W(h))-v_\ell(\sigma(h)),0)\).

**When this covers the entire odd part.** Put \(k=v_2(n)\) and let
\(r>0\) be the number of distinct odd prime divisors. If the test
covers every odd component, then even with unrestricted \(k\),

    n ≤ 2^[2^(60(r+1))].

Here one may use \(W(2^k)=1+k2^{k+1}\) and \(\sigma(2^k)=2^{k+1}-1\)
to compute the order difference. It vanishes whenever \(\ell\mid k\).
For example, a solution that is a perfect cube with every odd prime
divisor congruent to 1 modulo 3 satisfies this double-exponential
rank bound. As usual, pure powers of two are excluded from the
absolute height assertion. None of these implications asserts the
existence of an exception.

**Proof.** If \(p\equiv1\bmod\ell\), the geometric sum for
\(\sigma(p^e)\) reduces to \(e+1\), and the weighted sum for \(W(p^e)\)
reduces to \(1+\cdots+(e+1)\). Twice that last number is
\((e+1)(e+2)\). Thus both exact moments are units modulo \(\ell\)
under the stated test. At an approximation retaining the base but
discarding its reciprocal power, the denominator and the two
numerators are

    (e+1)(p−1)²,     p[(e+1)(p−1)−1],     p(p−1).

Their respective valuations are \(2v,0,v\), with \(v=v_\ell(p-1)\).
Fully discarded factors have denominator \(e+1\) and numerators
\(e+1,1\), all units. Consequently if \(V\) is the sum over retained
bases, the three global valuations are \(2V,0,V\).

Set \(f=W(h),g=\sigma(h),T=2h\tau(h)\). In the all-exact equation
\(TD=fX+gY\) the valuations above vanish, so
\(v_\ell(T)\ge\min(v_\ell(f),v_\ell(g))\). For an approximation with
\(V>0\), that equation would have left-hand valuation
\(v_\ell(T)+2V\) and right-hand summand valuations \(v_\ell(f)\) and
\(v_\ell(g)+V\). If these last two differed, their minimum would
be the valuation of their sum and strictly smaller than the left-hand
valuation. Therefore a retained set must satisfy
\(V=v_\ell(f)-v_\ell(g)\). An approximation that drops some factors
and retains none has strictly smaller score than the exact target.
The preceding adaptive size estimate and its scalar absorption now
give the polynomial cofactor bound. Stripping the eligible components
does not change either cofactor valuation. For the absolute rank bound,
combine the physical size estimate with the earlier independent
estimate for \(2^k\) in terms of the largest odd exponent.

**Lean.** The source package includes:

- PrimeModeOrder245212.resonance, the necessary valuation equality;
- PrimeCofactorHeight245212.finite_sum, the subset-sum test;
- PrimeCofactorInteger245212.original, the direct stripping theorem;
- PrimeRankInteger245212.original, .divides_order and .cubes, the
  whole-integer double-exponential bounds and the perfect-cube case.

All of these names are in the OMA namespace.
