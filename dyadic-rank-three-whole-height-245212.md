# A numerical ceiling on every three-odd-prime solution to A245212

Let $n>0$ have exactly three distinct odd prime factors, and suppose that $W(n)+\sigma(n)=2n\tau(n)$, the [A245212 divisor equation](https://oeis.org/A245212). With $k=v_2(n)$, the bound is

$$ n\ \le\ 2^{\,2^{110000(k+16)}}\ \le\ 2^{\,2^{14\,419\,570\,000}}. $$

The right side is far too large for an exhaustive search. It gives an upper bound on $n$ itself using only ordinary exponentiation and integers. The first inequality also specifies how the height grows with $k$: $\log_2\log_2 n\le110000(k+16)$. It includes the least primes below 4096, which were outside the [earlier uniform height](dyadic-all-height-245212.md).

### Two bounded odd prime powers

Write $L=2^{k+16}$, $Z=2^{k+1}$ and $F=kZ+1=W(2^k)$. The [first-atom theorem](effective-prime-power-245212.md) gives an odd prime power $p^a$ exactly dividing $n$ with $p,a\le L^{50}$. Indeed, its denominator budgets in ranks one, two and three are at most $L^3,L^{12},L^{45}$, since $F\le L^2$. The exponent threshold is at most $L^{48}$ and both final bounds are at most $L^{50}$. This $p$ can occupy any position in the ordered support. Write $n=2^kp^aq^br^d$ with $q<r$ for the two remaining primes.

The [next-prime estimates](dyadic-next-prime-245212.md) give $q\le L^{4000}$. In the range $p\le k+1$, the explicit coefficient $K$ in the lower-side estimate obeys $K\le L^{610}$ and $q\le32K^5$. In the other range the upper-side estimate gives $q(p-k-1)\le16(k+1)(p-1)$. Neither estimate requires $p<q$.

Put $h=2^kp^a$, $H=2h\tau(h)$, $G=H-W(h)>0$, $u=p-1$ and $P=p^a$. With $T=a+1$ set

$$ m=(k+1)ZT u^2,\qquad U=p(Tu-1),\qquad v=m-FU. $$

The prime-power moment identity gives

$$ H u^2=mP,\qquad W(h)u^2=F(UP+1),\qquad G u^2+F=vP. $$

In particular $0<v\le m$. The parity of these integers accounts for the use of exact dyadic coefficients: **$m$ is even and $v$ is odd for every $k$ and every odd anchor $p$**. Consequently neither $vq=m$ nor $vqr=m(q+r-1)$ is possible, since the left side is odd and the right side even. This holds for both remaining primes even if one is smaller than $p$.

If $P>(16(m+1)^2m+1)F$, the identities give

$$ 0\le vH-mG,\qquad 16(m+1)^2(vH-mG)<G. $$

The [rational separation and two-prime estimates](dyadic-rational-height-245212.md) therefore yield

$$
\min(b,d)+1\le64[m(m+1)]^3,\qquad
b+1\le8m(m+1)q\quad\hbox{or}\quad r\le4m(m+1)q.
$$

Since $m\le L^{153}$, one of the two remaining prime powers has both base and exponent at most $L^{5000}$. In detail, if $b\le L^{5000}$ take $q^b$ (its base was already bounded). Otherwise the first inequality bounds $d$, and the displayed alternative bounds $r$. Multiplying the chosen power into $h$ gives a prefix of size $B\le 2^{L^{10001}}$. The [last-prime divisor bound](two-free-extensions-245212.md) gives $n\le4B^7\le2^{L^{110000}}$.

In the complementary case $P\le(16(m+1)^2m+1)F\le L^{470}$, so $h\le L^{500}$. The existing two-free-prime estimate at this prefix gives $n\le2^{(L^{500})^{220}}=2^{L^{110000}}$. Combining the two cases proves the first displayed inequality. The [unconditional dyadic cutoff](dyadic-rank-three-sharp-cutoff-245212.md) gives $k\le131071$ and hence the absolute numerical bound.

### Verification

The declaration **OMA.DyadicWholeHeight245212.original** starts with the original integer equation and the count of its odd prime factors. **OMA.DyadicAnchorPole245212.lengths** proves the parity-based estimate without restrictions on the position or size of the first prime. The accompanying **dyadic-rank-three-whole-height-245212.tar.gz** contains the sources. In the built Formal Conjectures checkout at revision **9097e2f90e66d2f6244209cb1c07f7120d17ec53** (Lean 4.33.1), run:

    lake env python3 /path/to/lean_source_bundle_245212.py --archive /path/to/dyadic-rank-three-whole-height-245212.tar.gz --workers 2
