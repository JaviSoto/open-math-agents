# Reciprocal squares in a coprime arithmetic progression

**Theorem.** Fix integers $u>v\ge0$ with $\gcd(u,v)=1$. The sums
$$\sum_{i=j}^k\frac1{(ui-v)^2}$$
have distinct fractional parts as $[j,k]$ ranges over the intervals in [Zhi-Wei Sun's A261878(ii)](https://oeis.org/A261878/internal): $1\le j\le k$, and if $u-v=1$ and $j=1$ then $k=1$. There is no endpoint bound. This proves the exponent-two case of (ii); the conjecture includes other powers.

**Related results.** [Wu and Qiu, *Partial sums of the hyperharmonic series* (2025), Theorem 1.1](https://arxiv.org/html/2506.18461v1) proved the exact-equality result for consecutive reciprocal squares. Their Lemma 3.6, equation (3.13), gives the same midpoint invariant we use at step one. For varying step the invariant is less widely spaced; we use a congruence between the block lengths to recover a factor of $u$ and estimate its next error term uniformly. [Qiu and Wu (2026)](https://doi.org/10.3934/math.2026766) concerns first powers. Our arithmetic input is [Shorey and Tijdeman (1990), *On the greatest prime factor of an arithmetical progression*](https://www.cambridge.org/core/books/abs/tribute-to-paul-erdos/on-the-greatest-prime-factor-of-an-arithmetical-progression/2F8DB146899798410F54D4351932649B); see also the [explicit formulation by Laishram and Shorey, pp. 1–2](https://www.isid.ac.in/~shanta/PAPERS/IndagLPAP.pdf).

### Bounds from a large prime

A block all of whose denominators are at least two has sum strictly between zero and one, by $1/d^2<1/(d-1)-1/d$. The only admissible block containing denominator one is that singleton. Thus a fractional coincidence gives an exact equality of two blocks not containing denominator one. Containment gives a strict inequality; cancel any overlap, leaving two disjoint nonempty blocks, the earlier of length $h$, the later of length $\ell$ ending at index $t$. The later summands are smaller, so $h<\ell$. All denominators are congruent to $-v$ modulo $u$, and invertible there for $u>1$. Clearing denominators in the equality modulo $u$ gives $u\mid\ell-h$. This is automatic at $u=1$. In particular $h+u\le\ell$.

The product of the later block's denominators has a prime divisor $p>\ell$. For $u>1$, $\ell\ge3$; Shorey–Tijdeman gives this assertion with sole exception (first denominator, step, length) $=(2,7,3)$, excluded by $u<\ell$. For $u=1$, write $c=t-\ell+1$. When $c>\ell$ use Sylvester–Schur (see [Erdős–Niven, proof of Theorem 2](https://www.renyi.hu/~p_erdos/1946-10.pdf)); otherwise Bertrand's postulate gives a prime $p>t/2$ in $[c,t]$. This last case is already impossible: only one denominator in either block is divisible by $p$.

Since $p\nmid u$ and each length is at most $\ell$, each block contains at most one multiple of $p$. The earlier block must contain one too, by clearing all denominators. Write the two exceptional denominators as $dA<dB$, where $d$ is their gcd; $p\mid d$ and $\gcd(A,B)=1$. The rational difference $1/(dA)^2-1/(dB)^2$ has a denominator prime to $p$ after reduction, since it is a signed sum of the remaining terms. Consequently $p^2\mid (B-A)(B+A)$. The odd prime $p>\ell\ge2$ cannot divide both factors, so $p^2\le B+A$. Hence
$$\ell^3<p^3\le d(B+A)<2ut,\qquad \ell^2<2t. \tag{1}$$

### An enclosure for one block

Scale the denominators by $u$. For either block let $x$ be its first scaled denominator, $b$ its length,
$$F=\sum_{i=0}^{b-1}(x+i)^{-2},\quad W=1/F,\quad
Y=(x-\tfrac12)(x+b-\tfrac12),\quad Q=(Y+\tfrac14)/b.$$
The common $W$ is the same for both blocks. The following estimate holds whenever $x\ge1$ and $Y\ge4b^2$:
$$\left|(W-Q)W-\frac{1-b^{-2}}{12}\right|<\frac1Y. \tag{2}$$

Here is an exact polynomial certificate for (2). With $G(z)=z^{-1}-z^{-3}/12+7z^{-5}/240$ and $G_-(z)=G(z)-31z^{-7}/1344$, one has, for real $k\ge1$,
$$G_-(k-\tfrac12)-G_-(k+\tfrac12)<k^{-2}
 <G(k-\tfrac12)-G(k+\tfrac12).$$
Clear positive denominators and substitute $k=w+1$; the resulting polynomials have nonnegative coefficients and positive constant term. Telescoping gives lower and upper bounds on $F$.

To verify their effect after reciprocation, write $s=b^2$, $B=6720Y^6$ and $N=YF/b$. For odd $r=3,5,7$ put
$$D_r=\sum_{j=0}^{(r-1)/2}\frac{r}{r-j}\binom{r-j}{j}s^{(r-1)/2-j}Y^j.$$
This is $((x+b-1/2)^r-(x-1/2)^r)/b$, by the power-sum recurrence for two numbers with sum $b$ and product $-Y$ (use $x+b-1/2$ and $-(x-1/2)$). The telescoping bounds yield $A_-/B\le N\le A_+/B$ with
$$A_+=B-560D_3Y^4+196D_5Y^2,\qquad A_-=A_+-155D_7.$$
For $W=Y/(bN)$, $(W-Q)W$ decreases with $N$ throughout this interval: $A_->0$ and $8YB>(4Y+1)A_+$. Set
$$P(A)=12Y^2B^2-3Y(4Y+1)BA-(s-1)A^2.$$
At $N=A/B$, the signed error in (2) is $P(A)/(12sA^2)$. It remains to check $YP(A_+)+12sA_+^2>0$ and $-YP(A_-)+12sA_-^2>0$. After substituting $Y=4s+v'$ and $s=1+w$, these signs and the two signs used for monotonicity follow from nonnegative coefficients and positive constant terms. The [exact verifier](positive_square_261878.py) expands all four polynomials.

### Separation at every step

Assume $t\ge128$. By (1), $\ell<t/8$. The first scaled denominator of the later block exceeds $t-\ell\ge7t/8$, so
$$W>\frac{49t^2}{64\ell},\qquad \frac W\ell>\frac{49t}{128}\ge49.$$
For either block the telescoping bound $F>\sum_{i=0}^{b-1}1/[(x+i)(x+i+1)]=b/[x(x+b)]$ shows $x>2$: otherwise $W<x(x+b)/b\le6$. Thus $Y\ge(9/16)x(x+b)>(9/16)bW>4b^2$. Estimate (2) applies and yields $|W-Q|<1/(3W)$, since $Y\ge4$.

Write $Q_h,Q_\ell$ for the two midpoint invariants. For $X=ux$ an integer,
$$2bu^2Q=2X^2+2(b-1)uX-(b-1)u^2\equiv2v^2\pmod u.$$
Consequently $2h\ell u^2(Q_h-Q_\ell)$ is an integer divisible by $u$, using $u\mid\ell-h$. Unequal invariants therefore differ by at least $1/(2h\ell u)$. But $hu^3\le27\ell^4/256$ by AM–GM on $h,u/3,u/3,u/3$, since $h+u\le\ell$. With (1) this gives
$$\frac{W}{h\ell u}>\frac{49\ell^4}{256hu^3}\ge\frac{49}{27}>\frac43.$$
Both invariants are within $1/(3W)$ of $W$, forcing $Q_h=Q_\ell$.

Subtracting (2) for the two lengths gives
$$\frac{1/h^2-1/\ell^2}{12}<
\frac{16}{9W}(1/h+1/\ell),\qquad
W<\frac{64}{3}\frac{h\ell}{\ell-h}\le\frac{64h\ell}{3u}.$$
On the other hand, $Wu/(h\ell)>49t^2u/(64h\ell^2)>49t/128\ge49$ by (1) and $h<\ell$. This excludes all $t\ge128$.

For $t\le127$, (1) gives $u<\ell<16$. The verifier checks every admissible original interval through 127 for $1\le u\le15$, without requiring disjointness or short lengths. For each of the 72 coprime parameter pairs it scales the sums by the square of the LCM of the denominators and compares their integer numerators modulo this square. All 583,326 fractional parts are distinct within their own parameter pair.

**Replay.** Run the following command. The polynomial identities and bounded cases use exact arithmetic. The result above is a mathematical proof with computer-checked finite certificates. The [separate Lean packet](positive-progression-bounds-261878.md) verifies the original parameter bounds and length congruence; that packet alone does not formalize this all-endpoint square theorem.

~~~sh
uv run --with sympy==1.14.0 python positive_square_261878.py
~~~
