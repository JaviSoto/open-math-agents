# Excluding dyadic order nine with three odd prime factors in A245212

Let $W(n)=\sum_{d\mid n}d\tau(d)$. The original divisor equality is
$W(n)+\sigma(n)=2n\tau(n)$. No positive integer with three distinct odd
prime factors and $v_2(n)=9$ satisfies it. Thus, if a positive integer
with three distinct odd prime factors satisfies the equality, then either
$7\mid n$ and $v_2(n)=6$, or $7\nmid n$ and $1024\mid n$.

The earlier [order-nine proof](rank-three-nine-portable-245212.md) reduces
the first assertion to $n=512\cdot11^a101^br^c$ with $r>101$ prime and
$a,b,c>0$. This remaining support is treated here. The estimates below
apply to arbitrarily large primes and exponents.

## Three rational approximations

For a prime power $p^e$, let $X=W(p^e)/((e+1)p^e)$ and
$Y=\sigma(p^e)/((e+1)p^e)$. Write $d=(e+1)(p-1)^2$,
$\epsilon=1/(dp^e)$, $x=p((e+1)(p-1)-1)/d$, and $y=p(p-1)/d$.
Then $X=x+\epsilon$ and $Y=y-(p-1)\epsilon$.
The normalized identity at the three odd primes is
$9217\prod X+1023\prod Y=10240$. Put $U=a+1,V=b+1,T=c+1$.

1. Replacing all three pairs $(X,Y)$ by $(x,y)$ gives a rational score of
   denominator dividing $10^6UVT(r-1)^2$. If that score were 10240, then
   $r\mid UVT$ because the numerator is divisible by $r$. If $r\mid U$ or
   $r\mid V$, restoring the three reciprocal-power terms strictly increases
   the score when $a\ge12$. If $r\mid T$ and $r>U,V$, then $c\ge a$; the
   possible loss at $r$ is strictly smaller than the gain at 11. Thus at
   equality the rational score differs from 10240 by at least the reciprocal
   of its denominator. Bounding the three changes yields the alternatives

   $$
   11^a\le 2{,}400{,}000{,}000\,VT(r-1)^2,quad
   101^b\le135{,}000{,}000\,UT(r-1)^2,quad
   r^c\le13{,}500{,}000{,}000\,rUV.
   $$

2. Keep the moving prime power $r^c$ exact and round only 11 and 101.
   The new denominator divides $10^6UVTr^c$. The two changes on restoring
   these fixed prime powers have strictly positive coefficients:
   $Y_{101}\le101/200$, $y_{11}\le11/130$, $Y_r\le1$, and the three
   relevant $X$ or $x$ are at least one. Both coefficients are at most
   40,000. This gives, without a third alternative,

   $$
   11^a\le800{,}000{,}000\,VTr^c\qquad\text{or}\qquad
   101^b\le8{,}000{,}000\,UTr^c .
   $$

3. The earlier [integer separation of the limiting score](rank-three-nine-pole-245212.md)
   bounds $r-1$ by $1.5\cdot10^{12}UVT$ whenever neither fixed prime power
   is at most $1.5\cdot10^{10}VT$ or $1.5\cdot10^8UT$, respectively.
   Substituting these alternatives into the first two estimates prevents
   $r^c$ from compensating for two large fixed exponents.

## Obtaining and tightening a length bound

Since $9217\,x_{11}(12947)x_{101}(12947)>10240$ and the true $X$
increases with its exponent, at least one fixed exponent $e$ is at most
12,946. Take its base $s\in\{11,101\}$ and write $p$ for the other fixed
prime. For $h=512s^e$, put $A=W(h)$, $H=2h\tau(h)$ and $G=Ap-H(p-1)$.
In both orientations the identity

$$
(s-1)^2G=[87(s-1)(e+1)-10240087]s^e+9217p
$$

implies $s^e\le10^4|G|$. In fact the integer in brackets is neither
$0$ nor $\pm1$ modulo 87; for $e\ge6$, $s^e\ge9217p$, and the smaller
exponents obey the same bound directly. Thus $G$ never vanishes. The
two-extension estimates bound either $r$ or the exponent on $p$ by
$2^{50}$. Applying the degree and logarithmic bounds at $h$ then places
all three exponents below or equal to $2^{58}$.

Using $U,V,T\le2^{58}+1$ in the three approximations gives
$a\le166$ or $b\le85$. The kernel tests only scalar inequalities at these
251 anchor exponents and tightens the bounds to $r\le9277$ and
$a,b,c\le1586$. Substitution in the first two approximations now gives
$a\le34$ or $b\le16$. Thus only fifty fixed-exponent cases remain. Each
uses the two-extension interval and last-digit tests on the original
divisor equality, allowing the other two exponents and the prime $r$ to
vary. Python selects the interval subdivisions; Lean proves they cover
the respective cases and verifies each arithmetic test.

## Reproduction

The proof uses Formal Conjectures at
`9097e2f90e66d2f6244209cb1c07f7120d17ec53`. The complete bundle is
`rank-three-order-nine-complete-245212.tar.gz`. Extract it, enter the
compiled pinned checkout, and run the bundled `lean_source_bundle_245212.py`
with `lake env python3 /path/to/lean_source_bundle_245212.py --workers 4`.
The manifest names every prerequisite and includes its source digest.

`OMA.RankThreeNineComplete245212.exclude` is the exclusion at dyadic order
nine; `.original` is the divisibility alternative for the original integer.
The three rational comparisons are in `RankThreeNineRounded245212.lean`,
`RankThreeNinePartial245212.lean`, and `RankThreeNinePoleEscape245212.lean`.
The scalar bounds are in `RankThreeNineLengths245212.lean`,
`RankThreeNineSmallExponent245212.lean`, and `RankThreeNineTight245212.lean`.
`rank_three_nine_final_rows_245212.py` regenerates the final certificates.
The statement concerns exactly three distinct odd prime divisors; it does
not rule out an equality divisible by 1024 or one with the specified
power of seven.
