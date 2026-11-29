# An absolute dyadic order bound of 26,144 at odd rank three

Let \(n>0\) satisfy the [A245212 divisor equation](https://oeis.org/A245212), with exactly three distinct odd prime factors. Write \(n=2^kp^aq^br^d\) with \(p<q<r\) and \(a,b,d>0\). Then
\[
                        k\le26144,\qquad p\le78431 .
\]
The [previous bounds](dyadic-rank-three-sharp-cutoff-245212.md) were 131,071 and 393,212, respectively. The [lower side](frontier-dyadic-order-cutoff-245212.md), \(p\le k\), already has \(k\le11492\). We treat the other two positions below.

### The upper side: \(p\ge k+2\)

Suppose \(k\ge26145\). The rank-three Euler bound gives \(p<3k\). Direct integer comparison gives
\[
                (3k)^{1608}<2^k
\]
at \(k=26145\); it continues to hold since \((k+1)^{1608}\le2k^{1608}\). In particular \(p\ge8192\) and \(p^{400}\le2^{k+1}\). We will derive the reverse strict inequality \(2^k<p^{1608}\).

The existing two-terminal estimates give \(q\le p^3\), together with
\[
 a+1\le p^9\quad\text{or}\quad
 \bigl(\min(b,d)+1\le p^{10}\ \text{and}\ (b+1\le p^6\ \text{or}\ r\le p^6)\bigr).
\]
Consequently we can select an odd prime power \(s^e\) with \(s\le p^6,\ e\le p^{10}\). Denote the other two powers by \(x^f,y^g\), with \(x<y\). We always have \(x\le p^3\), and either \(s\le p^3\) or \(y\le p^3\): select \(p^a\) if the first bound holds; otherwise take \(q^b\) if \(b\le p^{10}\), and \(r^d\) in the remaining case.

For \(h=2^ks^e\), set \(H=2h\tau(h)\), \(W(h)=\sum_{j\mid h}j\tau(j)\), and \(G=H-W(h)>0\). If \(e\le11\), retain \(s^e\) in the rational approximation \(v/m\) to \(G/H\); otherwise retain only its leading terms. In the latter case \(m=(k+1)(e+1)(s-1)^2\), and the correction due to \(s^{-e}\) is small enough already at \(e=12\). Indeed, for \(12\le e<80\), \(m\le80s^3\). With \(F=16(m+1)^2m+1\), this gives \(4F(k+1)\le2^{26}s^{10}\le s^{12}\le s^e\); for \(e\ge80\) use \(s^e\ge p^{80}\). The dyadic correction is controlled by \(p^{400}\le2^{k+1}\). The condition \(s-1>k\) separates the leading quotient from the one- and two-prime poles.

In each case \(0<v\le m\), \(m+1\le p^I\), with the following exponents:

| Approximation | \(s\le p^3\) | \(s>p^3\) |
| --- | ---: | ---: |
| \(e\le11\): retain the full power | 35 | 68 |
| \(e\ge12\): use the leading terms | 18 | 24 |

The two remaining powers satisfy
\[
 \min(f,g)+1\le64[v(m+1)]^3,\qquad
 f+1\le8v(m+1)x\quad\text{or}\quad y\le4v(m+1)x .
\]
Thus another prime power has both base and exponent at most \(p^{6I+1}\). Incorporating that power into \(h\) and applying the last-prime height bound gives \(n\le p^{p^{6I+8}}\). In particular \(f+1,g+1\le p^{6I+9}\); if an exponent is at most 1608, its length costs only \(p\).

Now use the [adaptive denominator comparison](adaptive-cutoff-245212.md). Specify the bases \(s,x\) initially, and \(y\) too when \(s>p^3\). Their squared factors together with \(256(k+1)\) are at most \(p^{14}\) or \(p^{26}\), respectively. If \(e\le11\), specifying \(s^e\) contributes a further \(p^{33}\) or \(p^{66}\). Include the three exponent lengths. The length \(e+1\) costs at most \(p\) if \(e\le1608\) and \(p^{11}\) otherwise. Any still-undetermined base triples the total degree; each undetermined power of exponent at most 1608 doubles it. Higher powers already exceed \(p^{1608}\).

| Largest resulting degree over the choices of short powers | \(s\le p^3\) | \(s>p^3\) |
| --- | ---: | ---: |
| Full power retained | 1608 | 1022 |
| Leading terms used | 1596 | 724 |

For example, the maximum \(1608=6(14+33+1+219+1)\) occurs when \(s\le p^3,\ e\le11\), and exactly one of \(f,g\) is short. This gives \(2^k<p^{1608}\), contradicting \(p<3k\) and the initial comparison. Hence \(k\le26144\) here. If \(p\ge13\), the Euler bound then gives \(p\le78431\).

### The boundary: \(p=k+1\)

The existing boundary argument gives \(q\le p^4\) when \(p\ge4096\), and \(q\le p^2\) when \(a<48\) and \(p\ge8192\). If \(p\ge23784\), direct comparison gives \(p^{1636}<2^p\), with persistence by the same doubling estimate; hence \(q^{60}<2^p\). For \(a\le23\), the short-exponent bound \(2^p\le q^{768}\le p^{1536}\) contradicts this. For \(a\ge24\), the two bounds for \(q\) yield \(q^{12}\le p^a\), distinguishing \(a<48\) from \(a\ge48\). The boundary comparison gives \(2^p<q^{409}\le p^{1636}\), again a contradiction. Thus \(p\le23783\) on the boundary.

### Replay

**OMA.HighTwelveOriginal245212.original** states the combined bounds directly for positive integers satisfying the equation with three odd prime factors. **upper-dyadic-order-cutoff-245212.tar.gz** contains 185 Lean sources and the replay helper; SHA-256 **16fc30ec08a2b76176ca9b8dc0b867a577afabbc0eff0db464400b7aac599b08**. From the built Formal Conjectures checkout at **9097e2f90e66d2f6244209cb1c07f7120d17ec53**, Lean 4.33.1:

    lake env python3 /path/to/lean_source_bundle_245212.py --archive /path/to/upper-dyadic-order-cutoff-245212.tar.gz --workers 2
