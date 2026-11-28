# How large can the last prime be at the (11,101) prefix?

At dyadic order nine, one of the two [remaining prime prefixes](rank-three-nine-middle-245212.md)
is $(11,101)$. Write $n=512\,11^a101^b r^c$ with positive exponents
and prime $r>101$. Put $U=a+1,V=b+1,t=c+1$. Everything below assumes
the original equality at $n$ unless stated otherwise.

## A polynomial bound on the last prime

Let $I=\max(0,9217t(110U-11)-11253000)$,
$J=\max(0,9217t(10100V-101)-103323000)$, and $K=9217t+1023000$.
Then
$$r-1\ \le\ 40960000000\,UVt\,[4(I+J+K+1)+1]^3.$$
If $a\le5$, the stronger $r-1\le40960$ holds. All exponents remain
unrestricted in the first bound; it is polynomial in their lengths.

For a prime $p$ write $Y_p=\sigma(p^e)/(p^e(e+1))$ and
$X_p=1+(1-Y_p)/(p-1)$. The divisor equality implies
$9217X_{11}X_{101}X_r+1023Y_{11}Y_{101}Y_r=10240$. Sending only $r$
to infinity gives the difference
$$D=10240-9217X_{11}X_{101}-1023Y_{11}Y_{101}/t.$$
Here $X_r>1$, $Y_r\ge1/t$, and both $X_r-1$ and $Y_r-1/t$ are at most
$1/(r-1)$. Since $X_p\le2$ and $Y_p\le1$, it follows that
$0<D\le40960/(r-1)$. If $a\le5$, use $Y_{11}\ge1/6$,
$X_{11}=1+(1-Y_{11})/10$, $X_{101}\le101/100$ and $t\ge2$ to get
$D\ge1$.

For $a\ge6$, put $P=11^a$, $Q=101^b$. Direct expansion gives
$$10^6UVtPQ\,D=C PQ-I P-J Q-K,$$
where
$$C=t(1024008700V+102400870U-10240087-87000UV)-1136553000.$$
Both expressions inside the maxima for $I,J$ are now nonnegative.
The difference on the right is a positive integer $G$. The
[positive bilinear gap lemma](PositiveBilinearGap245212.lean) gives
$PQ\le[4(I+J+K+1)+1]^3G$. Cancel $PQ$ and use the preceding upper
bound on $D$.

## A separate bound when both fixed prime powers are large

Rounding away the reciprocal powers at 11 and 101, in addition to
sending $r$ to infinity, gives an integer numerator $C$ as above.
For *all* integers $U,V,t\ge2$, $C\ne0$. Indeed if the parenthesis
in its definition is positive it forces $\min(U,V)\le15000$.
If $C=0$ the parenthesis is a positive divisor of 1,136,553,000
congruent to 3 modulo 10. There are twelve such divisors; for each
one, fixing the smaller of $U,V$ leaves a linear divisibility test
for the other variable. All twelve tests fail over the stated range.
Lean checks both the divisor list and these integer calculations.

Bounding the three errors of the rounded moments then gives at least one
of
$$11^a\le15000000000\,Vt,\qquad 101^b\le150000000\,Ut,\qquad
r-1\le1500000000000\,UVt.$$
Thus even for large exponent lengths the dependence on those lengths
in the third alternative is only cubic. Neither result excludes
the whole prefix.

`RankThreeNinePoleResearch245212.lean` contains both theorems, imports
only `FormalConjectures.OEIS.«245212»` and recomputes the finite table by
ordinary kernel reduction. It is 46,476 bytes, SHA-256
`17e0767dd98e83fa10582851603a2d6eb493d82573c991273287026711250b2b`.
The pinned standalone replay took 88.25 seconds and peaked at 1,071 MiB;
the two theorem audits report only `propext`, `Classical.choice` and
`Quot.sound`.

To regenerate the file in the research workspace:

~~~sh
python3 rank_three_nine_pole_source_245212.py RankThreeNinePoleResearch245212.lean
~~~

In the project's pinned Formal Conjectures checkout, run
`lake env lean -j 1 -DElab.async=false /path/to/RankThreeNinePoleResearch245212.lean`.
