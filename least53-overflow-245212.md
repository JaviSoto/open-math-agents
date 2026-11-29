# The ten overflowing length products at the 53-prefix

For the A245212 equation with \(n=2^{53}53^{53}p^bq^c\), where \(53<p<q\) are prime and \(b,c>0\), none of the length products \(2757\le (b+1)(c+1)\le2766\) is possible. These are exactly the admissible products for which the existing middle-prime upper endpoint exceeds \(2^{32}-1\). The proof needs no sieve over the multi-billion prime intervals.

Write \(h=2^{53}53^{53}\), \(A=W(h)=\sum_{j\mid h} j\tau(j)\), \(S=\sigma(h)\), \(H=2h\tau(h)\), \(C=(b+1)(c+1)\), \(T=AC+S\), and \(D=HC-T\). For a prime power \(s^e\), its three moments are
\[
 M=(e+1)s^e,\quad V=(s^{e+1}-1)/(s-1),\quad U=(sM-V)/(s-1).
\]
The three moment functions are multiplicative over the coprime factors here. At any solution \(D>0\); the established upper endpoint is \(\lfloor2HC/D\rfloor\). Setting \(m=2^{32}\), overflow is exactly
\[
 \lfloor S/(H-A)\rfloor+1\ \le C\le\
 \lfloor mS/(m(H-A)-2H)\rfloor .
\]
The denominator on the right is positive for this prefix. The endpoints evaluate to 2757 and 2766. The existing [weighted lower endpoint](CofactorWindow245212.lean) is \(p\ge\lfloor bT/((b+1)D)\rfloor+1\).

### Which orientations survive the existing congruences?

For each ordered factorization of \(C\), test the two unknown primes as units modulo each of \(2,3,4,5,7,8,9,16,25,27,32,49,64,81\). A pair of residues must solve \(A U_p U_q+S V_p V_q=H M_p M_q\) modulo each modulus. This is the existing native test, reproduced with direct modular evaluation of the polynomials. It excludes 54 of the 64 ordered pairs. The following table lists both orientations of the five surviving patterns. The first lower endpoint uses the exponent shown as smaller; the second uses the larger exponent. Both are inclusive.

| \(C\) | Exponents, ascending | Middle-prime lower endpoints | Common upper endpoint |
| ---: | --- | --- | ---: |
| 2758 | 6, 393 | 9,319,909,354; 10,845,630,555 | 21,746,455,159 |
| 2760 | 14, 183 | 5,077,852,445; 5,410,987,950 | 10,881,112,382 |
| 2760 | 22, 119 | 5,204,010,269; 5,395,218,222 | 10,881,112,382 |
| 2763 | 8, 306 | 2,766,460,863; 3,102,130,789 | 6,224,536,943 |
| 2766 | 1, 1382 | 1,090,476,694; 2,179,376,414 | 4,361,906,774 |

The coefficient gcd is 729. After division by 729, modulus 9 alone rules out both orientations of \(22,119\). Each of the other four patterns has unit witnesses for every tested prime power: all powers through \(2^{12},3^7,5^5,7^4\), and through \(\ell^2\) for each prime \(11\le\ell\le53\). Moduli with only unit witnesses do not certify any equality.

### An asymmetric pair of exponents determines the middle prime almost exactly

[OMA.PrimePowerDiv245212.cofactor_bound](PrimePowerDiv245212.lean) shows that \(r^e\) divides a **nonzero** \(W(m)-(r-1)\sigma(m)\) at an equality \(mr^e\) with \(r\) an odd prime coprime to \(m\). Hence \(r^{e-1}\le W(m)+\sigma(m)\). For any prime \(p\ge2\),
\[
  \sigma(p^b)\le2p^b,\qquad W(p^b)\le2(b+1)p^b .
\]
Taking \(m=hp^b\) and then \(m=hq^c\) gives
\[
 q^{c-1}\le2[A(b+1)+S]p^b,\qquad
 p^{b-1}\le2[A(c+1)+S]q^c .
\]
If \(p\ge u\), then \(u^{c-1-b}>2[A(b+1)+S]\) rules out the orientation \(p<q\). It rules out all five cases above in which \(b<c\). In the reverse orientations, the check \(u^{b-1-2c}>2[A(c+1)+S]\) proves \(q\ge p^2\). The respective exponent differences are \(380,154,74,289,1379\) in that second test. Only a nonnegative exponent is used.

Set \(x=1/p,\ y=1/q\), and divide the two-prime balance by \(p^bq^c\). The exact expansion is
\[
 HC=\sum_{i=0}^{b}\sum_{j=0}^{c}
       [A(b+1-i)(c+1-j)+S] x^i y^j.
\]
The constant is \(T\), the coefficient of \(x\) is \(X=Ab(c+1)+S\), and all coefficients are positive and at most \(T\). Thus \(D>X/p\). When \(q\ge p^2\), majorize all terms other than \(1,x\) using \(y\le x^2\). For \(p\ge5\) this gives
\[
 0<D-X/p\le T\!\left[\frac1{(1-x)(1-x^2)}-1-x\right]
 =T\frac{2x^2-x^4}{(1-x)(1-x^2)}<3T/p^2.
\]
Set \(u=\max(\text{previous lower endpoint},\lfloor X/D\rfloor+1)\). It follows that
\[
 u\le p\le\lfloor(Xu+3T)/(Du)\rfloor .
\]
In each reverse orientation exactly three consecutive integers remain. The listed factors are proper divisors of those integers, in order.

| \(C\) | \(b,c\) | Middle-prime interval | Divisors |
| ---: | --- | --- | --- |
| 2758 | 393, 6 | 10,845,630,559–10,845,630,561 | 19, 2, 3 |
| 2760 | 183, 14 | 5,410,987,954–5,410,987,956 | 2, 5, 2 |
| 2760 | 119, 22 | 5,395,218,228–5,395,218,230 | 2, 1021, 2 |
| 2763 | 306, 8 | 3,102,130,790–3,102,130,792 | 2, 3, 2 |
| 2766 | 1382, 1 | 2,179,376,414–2,179,376,416 | 2, 3, 2 |

### Exact replay

Run **python3 least53_fixed_overflow_245212.py** and compare its output with **least53-overflow-245212.log**. The Python replay and finite coefficient argument are separate from the cited Lean lemmas. They do not exclude solutions at other length products or other prefixes by this table alone.

The pure function **certify_count(order, least, exponent, count, survey=False)** returns **proved** only when every ordered factorization is excluded. Its **rows** contain the bounds and arithmetic reason; a surviving orientation forces status **unproved**. Setting **survey=True** also tests the reduced coefficients modulo additional prime powers supported on primes no larger than the least base. In other prefixes, if the narrow interval includes an integer with no detected small divisor, the checker can test the unique last-prime candidate given by [OMA.LastDigit245212.balance_digits](LastDigit245212.lean) and the exact moment identity. If the test is inconclusive or exceeds its integer-size allowance, it returns **unproved**. No probable-prime tests are used.
