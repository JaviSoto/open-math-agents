# Two restrictions at dyadic order ten in OEIS A245212

Write $W(n)=\sum_{d\mid n}d\tau(d)$. The equation is
$W(n)+\sigma(n)=2n\tau(n)$. Throughout, $a,b,c$ are positive.

**The prefix $(13,67)$ is excluded.** No number
$1024\cdot13^a67^br^c$, with $r>67$ prime, satisfies the equation.
The product of the three Euler bounds gives $r\le5532$. For a prime
power $s^e$, replace its two normalized moments
$(X,Y)=(W(s^e),\sigma(s^e))/((e+1)s^e)$ by
$(x,y)=(1+(1-y)/(s-1),s/((s-1)(e+1)))$. Their errors are exactly
$(X-x,Y-y)=(1,-(s-1))/((e+1)(s-1)^2s^e)$.

If $a,b\ge47$, restoring either fixed power strictly increases the rounded
score: the coefficient of the positive error exceeds the opposing one by
the bound $3\cdot67<48\cdot2\cdot11$. Restoring the last power also
increases it when all three were rounded, by $3\cdot5532<48^2\cdot11$.
If $r^c$ is large, round all three factors. Otherwise retain $r^c$
exactly and round just the first two. In each case the resulting rational
number falls strictly below the integer target, so its distance from that
integer is at least the reciprocal of its denominator. The explicit
error bound in `RankThreePairRound245212.bounded` is smaller. This gives
$a\le46$ or $b\le46$. The 92 corresponding two-prime rows each pass the
exact arithmetic tests. For comparison, the older fixed-support
organization would enumerate 713 possible last primes and 145,176
exponent slots. Each of the 92 new rows covers a varying last prime.

**A uniform gap for the least prime 11.** Suppose
$1024\cdot11^a q^b r^c$ is a solution with $11<q<r$ prime. Put
$h=1024\cdot11^a$, $P=11^a$, $U=a+1$, and
$(A,S,H)=(W(h),\sigma(h),2h\tau(h))$. Then

$$a\le2047,\qquad q\le17{,}172{,}319{,}436{,}800,\qquad
 P\le 10\,|qA-(q-1)H|.$$

Indeed $100A=20481[11(10U-1)P+1]$, $10S=2047(11P-1)$,
$H=22528UP$. The harmonic count gives $D=H-A>0$, hence $U\le2048$.
For each of these $a$, the first-prime estimate is
$q\le 2HL/(DL-S)$ with $L=\max(4,\lfloor S/D\rfloor+1)$.
For the gap, $|qA-(q-1)H|=|H-qD|$. Outside the two neighbors of $H/D$
this is at least $D$. At either neighbor, test its parity and gap. The
2047 finite checks verify the stated constants; they do not enumerate primes.

A stronger restriction holds for one specific limiting equation. Write
$u=q-1$, $B=b+1$, $T=c+1$. If in addition

$$HBTu^2=q[AT(Bu-1)+Su],\qquad AT<Su,$$

then **$a\le33$**. Indeed $E=Hu-Aq>0$ and
$BTEu=q(Su-AT)$, giving $BT\le22520q$ by the gap and the formula for $S$.
Reducing the limiting equation modulo $P$ and cancelling $q$ gives
$P\mid20481T(Bu-1)-20470u$. The integer on the right is positive
and at most $20481TBq$. Thus $11^a\le20481\cdot22520q^2<11^{34}$.
The additional limiting equality and sign are necessary to invoke this
last bound; it does not exclude all least-11 inputs.

## Kernel replay

Formal Conjectures pin: `9097e2f90e66d2f6244209cb1c07f7120d17ec53`.
Extract either archive, enter the compiled pinned checkout, and run
`lake env python3 /path/to/extracted/lean_source_bundle_245212.py --workers 4`.

| Archive | Main Lean theorem |
| --- | --- |
| `rank-three-order-ten-13-67-245212.tar.gz` | `OMA.TenBounded13x67.exclude` |
| `rank-three-order-ten-eleven-gap-245212.tar.gz` | `OMA.RankThreeTenElevenGap245212.original` and `.face` |

Each archive contains every local source module. The rehearsal generator
for the 92 rows is `rank_three_ten_bounded_245212.py --pair 13 67`;
the archived Lean rows suffice for independent verification.
