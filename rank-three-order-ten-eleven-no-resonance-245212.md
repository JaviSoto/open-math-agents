# A nonvanishing rational approximation at dyadic order ten

Suppose $n=1024\cdot11^a q^b r^c$ satisfies $W(n)+\sigma(n)=2n\tau(n)$,
where $11<q<r$ are primes, $a,b,c>0$, and
$W(n)=\sum_{d\mid n}d\tau(d)$. Set $h=1024\cdot11^a$,
$(A,S,H)=(W(h),\sigma(h),2h\tau(h))$, $B=b+1$, $T=c+1$, and $u=q-1$.
Then the rational expression

$$ A\frac{q(Bu-1)}{Bu^2}+S\frac{q}{BTu} $$

**is unequal to $H$.** In the same circumstances both $b$ and $c$ are
at most $2^{85}$, independently of the largest prime. These are necessary
conditions; they do not decide the entire least-11 branch.

For the first assertion, the exact normalized $q$-factors differ from
their approximations by $+\epsilon$ and $-u\epsilon$ respectively,
where $\epsilon=1/(Bu^2q^b)$. The exact normalized $r$-factors satisfy
$X_r>1$ and $Y_r\ge1/T$. Thus, if the displayed expression equaled $H$,
restoring the $q$ correction would have to decrease the expression:
$AT<Su$. Clearing denominators gives
$HBTu^2=q[AT(Bu-1)+Su]$. The [11-adic argument](rank-three-order-ten-245212.md)
now forces $a\le33$. The low exponent is a consequence, not a hypothesis.

At those 33 prefix exponents the harmonic upper bound $Q_a$ for $q$
satisfies $S(Q_a-1)\le3A$ and $Q_a\le926$. Thus $AT<Su$ forces
$T=2$. Put $E=Hu-Aq$. Necessarily $E>0$ and $2Eu$ divides
$q(Su-2A)>0$. The bundled Lean table checks every integer
$12\le q\le Q_a$ for each $a$, and none meets those requirements.
For a cross-check restricted to primes, 659 candidates survived the two
positivity tests before divisibility, with the same result.

For the other exponent bounds use the already checked
$11^a\le10|Aq-H(q-1)|$ and $q<2^{44}$. On the high side, the first
exponent is bounded by $2A/(Aq-Hu)$; on the low side either
$b+1\le4Su/(Hu-Aq)$ or $r\le1+2Aq/(Hu-Aq)$.
The explicit moments of $1024\cdot11^a$ give $A\le2^{26}11^a$ and
$S\le2^{12}11^a$. Consequently $b\le2^{77}$ or $r\le2^{77}$.
In the first case a last-prime divisibility estimate bounds $c$.
In the second, round the two complementary powers, bound the smaller
exponent, and apply the same logarithmic estimate to the other one.
Both routes give the stated bound.

The complete theorem is `OMA.RankThreeTenElevenRestriction245212.original`.
Extract `rank-three-order-ten-eleven-restriction-245212.tar.gz` and from
the compiled Formal Conjectures checkout at
`9097e2f90e66d2f6244209cb1c07f7120d17ec53` run
`lake env python3 /path/to/lean_source_bundle_245212.py --workers 4`.
