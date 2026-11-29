# Excluding middle primes by projected residue classes

This gives a finite, exact check for the A245212 equation on \(h p^b q^c\) with \(h=2^k\ell^a,\ \ell<p<q\) prime, fixed \(k,\ell,a\), and fixed \(C=(b+1)(c+1)\). It is useful where \(b,c\) are close and [the two-variable size bound](least53-first-order-245212.md) leaves a long interval of possible middle primes. It returns **unproved** if the available tests leave any candidate unresolved.

For a moving prime \(p\), evaluate its three moment polynomials modulo \(m\):
\[
 U_b(p)=\sum_{i=0}^b(i+1)p^i,\qquad V_b(p)=\sum_{i=0}^bp^i,\qquad M_b(p)=(b+1)p^b .
\]
These formulas can be evaluated on any residue \(x\bmod m\) without inverting \(x-1\). For \(x\ne1\), calculate \(x^b\bmod m(x-1)^2\) first, then perform the two exact integer divisions in the closed forms for \(U,V\). At \(x=1\), use the triangular number, \(b+1\), and \(b+1\), respectively.

Set \(A=W(h),S=\sigma(h),H=2h\tau(h)\) and divide all three by their common gcd. An actual equality satisfies
\[
 A\,U_b(p)U_c(q)+S\,V_b(p)V_c(q)=H\,M_b(p)M_c(q).
\]
For a modulus whose prime divisors are strictly below the proven lower endpoint for \(p\), both moving primes must be units. Keep a middle residue \(x\) only when **some** unit \(y\bmod m\) satisfies this displayed equation modulo \(m\). Witnesses at different moduli need not be compatible: only a failed necessary condition is used to discard an integer.

To check a large interval, represent one period of this allowed set by bits. Doubling the period repeatedly produces a finite periodic mask. Shift that mask by the first integer of each segment modulo \(m\), then intersect the masks. Each segment contains at most \(2^{18}\) integers. The first pass uses \(64,81,125,49\) and primes from 11 to 127, omitting moduli whose prime divisor is not strictly below the middle lower bound. If more than 256 middle candidates remain, use further primes through 257 before the terminal check.

For each remaining candidate \(p\), put \(B=W(h)U_b(p),\,V=\sigma(h)V_b(p),\,J=2h\tau(h)M_b(p)\). The last-prime digit lemma gives a positive denominator \(E=(J-B)(c+1)-V\) and the sole possible last prime \(q=\lceil(Bc+V)/E\rceil\). Test \(p<q\), \(q\mid B+V\), and the exact balance using the three moment polynomials at \(q\). Neither base has to be certified prime for a rejection: even a composite surviving all numerical tests is reported as **unproved**. Exact equality on a genuine prime pair is therefore never discarded.

At \(k=\ell=a=53,\ C=2860\), the comparable exponent pairs \((b,c)=(51,54),(54,51)\) admit more than 220 million possible middle integers each before this sieve. In the first orientation no middle integer survives the residue masks through 127. In the second only one survives, and the terminal check rejects it.

For the same prefix, every product \(2757\le C\le8000\) is excluded. These 5,244 products have 40,391 ordered factorizations with both lengths at least two. The earlier size and congruence arguments resolve most of them; 147 orientations used the projected sieve, with just 302 middle-base candidates reaching its terminal comparison. A single-process replay took 54.16 seconds on the original host. This leaves the \(C>8000\) cases open in this report. The middle-prime upper endpoint for the near search with floor 8,000 is 24,057,556.

**fixed_count_projective_245212.py** exposes **certify_projected(order, least, exponent, count)** and reuses the two earlier verifiers. **fixed_count_projective_245212.py ORDER LEAST EXPONENT FIRST_COUNT LAST_COUNT** checks every requested product and prints a digest of its per-product results. It exits nonzero if any orientation remains unproved. The implementation was compared with direct double enumeration on 75 small modular problems; nine deliberately constructed exact polynomial equalities, including at segment boundaries, all survived the verifier. These finite computations use integer arithmetic outside the Lean kernel.

Replay the full fixed-count certificate using the three Python files in the same directory:

    python3 fixed_count_projective_245212.py 53 53 53 2757 8000

The exact expected output is in [least53-projection-245212.log](least53-projection-245212.log).
