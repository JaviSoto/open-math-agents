# On the side \(p\le k\), the dyadic order is at most 11,492

Let \(n=2^kp^aq^br^d\) satisfy the [A245212 divisor equation](https://oeis.org/A245212), where \(p<q<r\) are odd primes and \(a,b,d>0\). If \(p\le k\), then
\[
                         p\le k\le11492.
\]
The [earlier upper bound](dyadic-rank-three-sharp-cutoff-245212.md) for \(k\) was 131,071. The argument applies to arbitrary exponents and \(n\). It does not cover \(p>k\).

### Bounding the two unknown exponents

Assume \(p\ge1024\); otherwise the staircase \(k<2p\) suffices. The [middle-prime window](frontier-middle-prime-window-245212.md) gives \(q\le p^7\). Write \(h=2^kp^a\), \(H=2h\tau(h)\), \(G=H-W(h)\). Retain \(p^a\) exactly when \(a\le15\); for \(a\ge16\), replace its normalized divisor sums by their leading terms. The separating rational \(v/m\) for \(G/H\) has \(0<v\le m\) and \(m+1\le p^I\), with \(I=17\) in the exact case and \(I=5\) in the leading-term case. These are the two approximants used in the existing \(p^{p^{128}}\) height proof.

The single- and double-prime separation inequalities imply
\[
 \min(b,d)+1\le64[v(m+1)]^3,\qquad
 b+1\le8v(m+1)q \quad\text{or}\quad r\le4v(m+1)q.
\]
Take \(J=103\) or \(31\), respectively. Both estimates are at most \(p^J\), since \(6I+1\le J,\ 2I+8\le J\) and \(p\ge1024\). Either the full power \(q^b\) has both base and exponent bounded this way, or the full power \(r^d\) does. Inserting it into the cofactor and applying the last-prime height bound gives
\[
 n\le
 \begin{cases}
   p^{\,p^{106}} & a\le15,\\
   p^{\,p^{34}}  & a\ge16.
 \end{cases}
\]
In particular each of \(b,d\) is at most \(p^{106}\) or \(p^{34}\), respectively.

### Bounding the power of two

Use the [adaptive denominator comparison](adaptive-cutoff-245212.md) with the two bases \(p,q\) already specified. The coefficient \(256(k+1)p^2q^2\) is at most \(p^{18}\). For \(a\le15\), also specify \(p^a\), including its value and the factor \(a+1\) at a cost of at most another \(p^{16}\). For \(a\ge16\), include the factor \(a+1\le p^2\), but leave the power \(p^a\) for the adaptive comparison.

Call an exponent short if it is at most 852. For \(b,d\), a short length \(e+1\) costs at most \(p\); a long one costs at most \(p^{107}\) or \(p^{35}\) in the two cases. Omit long powers because they exceed \(p^{852}\). Including the remaining base \(r\) multiplies the total degree by three; each short power not already specified multiplies it by two. This gives the following worst-case degrees:

| Anchored exponent | Neither \(b,d\) short | Exactly one short | Both short |
| --- | ---: | ---: | ---: |
| \(a\le15\), power already specified | 744 | 852 | 432 |
| \(a\ge16\), power not specified | 540 | 672 | 528 |

For the second row, the numbers include the factor two if \(a\le852\). Thus \(2^k<p^{852}\). Direct integer comparison gives \(11493^{852}<2^{11493}\); this inequality persists since \((k+1)^{852}\le2k^{852}\) for \(k\ge11493\). As \(p\le k\), this excludes every \(k\ge11493\). For comparison, \(11492^{852}>2^{11492}\), so the last integer comparison alone cannot improve this cutoff.

## Lean verification

The archive **frontier-dyadic-order-cutoff-245212.tar.gz** contains 166 Lean sources and the replay helper; SHA-256 **ba394ea5cf1cddf773a7c78ef08bdb7e529a6a451bf0fe009da136f65e92faa7**. **OMA.FrontierOrderCutoff245212.original** proves \(k<11493\) directly from the A245212 equation and the prime factorization; **OMA.FrontierExponentHeight245212.original** proves the two integer-height bounds. Both audit to the three standard axioms. From a built Formal Conjectures checkout at **9097e2f90e66d2f6244209cb1c07f7120d17ec53** with Lean 4.33.1, run:

    lake env python3 /path/to/lean_source_bundle_245212.py --archive /path/to/frontier-dyadic-order-cutoff-245212.tar.gz --workers 2
