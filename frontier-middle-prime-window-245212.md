# Bounding the middle prime near the dyadic order in A245212

Suppose \(n=2^k p^a q^b r^d\) satisfies the [A245212 divisor equation](https://oeis.org/A245212), with \(p<q<r\) odd primes and positive exponents. On the side \(128\le p\le k\),

* \(q\le128p^5\) unless \(k=a=p\);
* \(q\le128p^6\) in all cases.

These replace the earlier [bound \(q\le2p^{87}\)](dyadic-next-prime-245212.md) in this sector. The values of the remaining prime and its exponent are unrestricted.

There is a sharper interval when the exponents are specified. Write
\[
 u=p-1,\quad z=k+1-p,\quad D=u(p-az)+z,\quad C=(b+1)(d+1),
 \quad \delta=CD-pu,\quad M=(k+1)(a+1)u^2.
\]
The [dyadic staircase](dyadic-prime-staircase-245212.md) gives \(az\le p\). We have
\[
 \delta>0,\qquad bMC<((b+1)q+b)\delta,\qquad
 a\ge4\ \Longrightarrow\ q\delta\le4MC.
\]
For example, at \(k=a=p\) one has \(D=1\) and \(M=(p^2-1)^2\). Thus
\(C>p(p-1)\); if \(C\ge2p(p-1)\), then \(q\le8(p^2-1)^2\).
The interval uses no powers such as \(p^a\), \(q^b\), or \(2^k\).

## Proof

Let \(h=2^k p^a\), \(m=q^b r^d\), \(H=2h\tau(h)\) and \(E=(H-W(h))C-\sigma(h)\), where \(W(x)=\sum_{t\mid x}t\,\tau(t)\). The cofactor inequalities give \(E>0\), \(qE\le2HC\) and \(bHC<((b+1)q+b)E\). Put \(Z=2^{k+1}, P=p^a, U=p((a+1)u-1)\), and \(T=(k+1)(a+1)\). Then \(H=TZP\) and \(D=Tu^2-kU\). The exact identity from the earlier next-prime proof becomes
\[
 ZP\delta=u^2 E+(Ck-u)Z+(CU-pu)P+C+u.
\]
All terms are nonnegative and \(E>0\). Hence \(\delta\ge1\), and the lower inequality follows by multiplying the weighted cofactor inequality by \(u^2\).

For the upper inequality, \(C\le CD=\delta+pu\le(pu+1)\delta\). When \(a\ge4\) the staircase gives \(k<2p\) and \(a\le p\), so \(U\le2p^3\), \(P\ge p^4\), and \(Z\ge32768p^{15}\) for \(p\ge128\). In particular \(4(pu+1)(U+1)\le Z\) and \(4(pu+1)k\le P\). The correction after \(u^2E\) in the identity is at most \(C(UP+kZ+1)\), and therefore at most \(ZP\delta/2\). This gives \(q\delta\le4MC\). Since \(CD\le(pu+1)\delta\), one also has \(qD\le4M(pu+1)\le32p^6\). If \(az<p\), then \(D\ge p\). If \(az=p\), primality gives either \(a=1,z=p\), again with \(D=p\), or \(a=p,z=1\), the exceptional diagonal.

For \(1\le a\le3\), keep the small power \(P\) exact. Write \(Y=TP,\ F=Y-kW(P),\ S=\sigma(P)\) and \(\Delta=FC-S\). The identity now reads
\[
 Z\Delta=E+CW(P)-S.
\]
Thus \(F,\Delta\ge1\), \(FC\le(S+1)\Delta\), and \(2(S+1)W(P)\le Z\) since \(P\le p^3\). It follows that \(qF\le4Y(S+1)\le64pP^2\). If \(a\le2\), this already gives the claimed fifth-power bound. If \(a=3\), the prime-power moment identities give \(Fu^2+k=DP\). Here \(D\ge p\), whence \(pP\le2Fp^2\); combining gives \(q\le128p^2P=128p^5\).

## Lean replay

The archive **frontier-middle-prime-window-245212.tar.gz** contains 22 Lean sources and the replay helper (SHA-256 **e7863127c5418b604e99ad42cb96209d8dbf82846487d35a373b8a5e8fb53d7f**). The declaration **OMA.FrontierRatioWindow245212.original** starts from the original divisor equation. Its only axioms are \(\mathtt{propext}\), \(\mathtt{Classical.choice}\), and \(\mathtt{Quot.sound}\). From a built Formal Conjectures checkout at **9097e2f90e66d2f6244209cb1c07f7120d17ec53** (Lean 4.33.1), run:

    lake env python3 /path/to/lean_source_bundle_245212.py --archive /path/to/frontier-middle-prime-window-245212.tar.gz --workers 2
