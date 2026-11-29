# The radii and strict ordering of the negative Fibonacci branches

Fix $k\ge3$ and use the notation of [the root bound](mane-negative-root-bound.md): $1-n=kq+r$, $0\le r<k$, and $\zeta_{n,k}$ measures roots in the parameter $\xi=x^k$. We prove the branch ordering discussed in [Mane, Conjecture 6.6, v5](https://arxiv.org/pdf/2507.11596), both at finite indices and in its asymptotic-slope sense. The residue $r=0$ also has an explicit limiting slope.

**Theorem.** For $1\le r<k$, $q\ge k+r+1$, except $(k,r)=(3,2)$, precisely one root parameter has $|\xi|>q/(r+1)$. It is simple, negative real and satisfies
$$q/(r+1)<|\xi|<q/r.$$
Thus for every $q\ge k$ the maxima $\zeta_{1-kq-r,k}$ are strictly decreasing in $r=1,\ldots,k-1$. Here the exceptional *last* branch at $k=3$ needs only the upper bound $\zeta\le q/2$. For $r+1\le q\le k+r$ the known single-factor expression gives $\zeta=q/r$; roots at $\xi=-1$ in that initial range do not change the comparison.

For fixed $k,r$, the limit $\lambda_{k,r}=\lim_{q\to\infty}\zeta_{1-kq-r,k}/q$ exists and is positive. If
$$S_r(v)=\sum_{h\ge0}\frac{v^{r+kh}}{(r+kh)!},$$
then $\lambda_{k,r}^{-1}$ is the least modulus of a nonzero complex zero of $S_r-S'_r$. When $r>0$ and $(k,r)\ne(3,2)$ this is the unique zero in the disk $|v|<r+1$ after removing the forced zero at the origin; it is real and lies in $(r,r+1)$. In particular $\lambda_{k,1}>\lambda_{k,2}>\cdots>\lambda_{k,k-1}$. Actual slopes when plotted against $|n|$ are $\lambda_{k,r}/k$.

### 1. One zero in a larger disk

Use $v=-q/\xi$, $R=r+1$. By equation (1) of the [root bound](mane-negative-root-bound.md), after dropping factors that do not vanish on $0<|v|\le R$, roots there are equivalent to zeros of
$$H_q(v)=v-r+\sum_{h\ge1}T_h(v)(v-a_h),\quad
T_h(v)=\frac{\binom{q-h}{r+kh}}{\binom qr}
\left(\frac{(v/q)^k}{(1-v/q)^{k+1}}\right)^h,\quad
a_h=\frac{(r+kh)q}{q-h}.$$
The finite sum ends at $\lfloor(q-r)/(k+1)\rfloor$. At $v=0$ the value is $-r$. On $|v|=R$, the ratio $|v-a_h|/|v-r|$ is largest at the positive real point $v=R$, since $r a_h\ge r(r+k)\ge R^2$: write the squared ratio as a fractional linear function of $\cos(\arg v)$ and differentiate. As $T_h$ has nonnegative Taylor coefficients, it suffices for Rouché's theorem to prove
$$\sum_{h\ge1} (a_h-R)T_h(R)<1. \tag{1}$$
This also makes $H_q(R)>0$. On the other hand $H_q(r)<0$ since $h=1$ occurs. Therefore the unique zero in the disk (with multiplicity) is in $(r,R)$.

We compare the summands in (1) to the explicit majorant
$$ (a_h-R)T_h(R)\le (kh-1)E_h,\qquad E_h=\frac{R^{kh}r!}{(r+kh)!}. \tag{2}$$
The exact quotient of the two sides is
$$\frac{1+Rh/((kh-1)q)}{1-h/q}
\frac{\prod_{j=0}^{(k+1)h-1}(1+(1-j)/(q-R))}
{\prod_{s=0}^{h-1}(1-s/q)}.$$
Match $j=(k+1)s+1$ against each $s$. Combine $j=0$ and $j=2$, whose product is at most one. The last unused factor $j=(k+1)h-1$ has $j-1\ge h+2$ if $k\ge4$, or $j-1\ge h+1$ if $k=3,r=1$. In the former case $Rh/(kh-1)\le2$; in the latter it is at most one. Hence this last factor absorbs both $1+Rh/((kh-1)q)$ and the division by $1-h/q$: use $(1-(h+d)/q)(1+d/q)\le1-h/q$ with $d=2$ or $1$ respectively. This proves (2).

For $r\le k-2$, the quantity $(k-1)E_1$ is at most $27/40$. Indeed $E_1$ increases with $r$ (the first factor in $\prod_{j=1}^k (r+1)/(r+j)$ is one, all others increase). At $r=k-2$, $(k-1)E_1=(k-1)^k(k-1)!/(2k-2)!$. Its values at $k=3,4$ are $2/3,27/40$. At $k\ge4$ its ratio at the next order is $(1+1/(k-1))^k\,k/(4k-2)\le(4/3)^4(2/7)<1$. Moreover $E_{h+1}/E_h\le b:=8/125$ for $h\ge1$: use $((k-1)/(2k-1))^k$ for $k=3,4$, and $2^{-k}$ above that range. Thus
$$\sum_{h\ge1}(kh-1)E_h\le (k-1)E_1\frac{1+b/(k-1)}{(1-b)^2}<1.$$

For $r=k-1$, $k\ge5$, the same estimate works with $(k-1)E_1\le5^5\cdot4\cdot4!/9!<83/100$ and $b=1/32$. The bound at $k=5$ persists because the next-order ratio is $(1+1/k)^k k(k+1)/(2(k-1)(2k+1))\le (11/4)(15/44)<1$ for $k\ge5$. For the last case $k=4,r=3$, $E_1=32/105$, $E_2=512/51975$ and $E_{h+1}/E_h\le (4/12)^4=1/81$ for $h\ge2$. The resulting bound is $3E_1+E_2(7-3/81)/(1-1/81)^2=47384/48125<1$. This proves (1) and the finite theorem.

### 2. The slopes

On each fixed compact disk $H_q$ converges uniformly to
$$H(v)=r!\sum_{h\ge0}\frac{v^{kh}(v-r-kh)}{(r+kh)!}
=r!v^{1-r}(S_r(v)-S'_r(v)).$$
For $r=0$ use $H_q(v)/v$ and $H(v)/v$ instead, removing the artificial zero at the origin. To verify uniformity, on $|v|\le A$ take $q>2\max(A,r)$ and extend the finite coefficient lists by zeros. Then
$$\frac{\binom{q-h}{r+kh}}{\binom qr}\le\frac{2^r r!q^{kh}}{(r+kh)!},\quad
|1-v/q|^{-(k+1)h}\le e^{2A},\quad \frac{q}{q-h}\le\frac{k+1}{k}.$$
This supplies a summable factorial majorant, also after dividing by $v$ when $r=0$ (the nonconstant powers are at least $k$ before division). The coefficient limits follow for each fixed $h$.

None of the normalized limits vanishes at zero. Each has a positive real zero: the roots-of-unity filter gives
$$S_r(v)-S'_r(v)=\frac1k\sum_{j=1}^{k-1}(1-\omega^j)\omega^{-rj}e^{\omega^jv},
\qquad \omega=e^{2\pi i/k}.$$
On the positive real axis the leading terms $j=1,k-1$ form a nonzero cosine times a positive exponential; all other terms, when present, have strictly smaller real exponent and cannot prevent sign changes at arbitrarily large $v$. Let $\delta$ be the smallest modulus of a zero of the normalized limit. Uniform convergence excludes zeros on every disk $|v|\le\delta-\epsilon$ for large $q$. Rouché on a small circle around a zero of modulus $\delta$ gives zeros of $H_q$ converging to it. At bounded $v$ the canceled factors $\xi=-1$ correspond to $v=q$ and have no effect. This proves $\zeta/q\to1/\delta$.

The same estimates (1) and (2), now with $T_h(v)=r!v^{kh}/(r+kh)!$ and $a_h=r+kh$, show $H(r)<0<H(R)$ and give precisely one zero in the disk for all the nonexceptional positive residues. The remaining branch $k=3,r=2$ has reciprocal slope at least $2$ by its finite upper bound. This completes the strict slope comparison. In fact the roots-of-unity filter for $k=3$ gives all nontrivial roots by
$$v=\frac{2\pi(2r-1+3j)}{3\sqrt3},\qquad j\in\mathbb Z,$$
discarding $v=0$. Consequently $\lambda_{3,0}=\lambda_{3,1}=3\sqrt3/(2\pi)$ and $\lambda_{3,2}=\sqrt3/(2\pi)$.

**Independent finite check.** Run `python3 mane_branch_check.py` with [the Schur checker](mane_branch_check.py) beside [the earlier recurrence script](mane_negative_root_check.py). Direct integer Schur counts find exactly one exterior root in each of 975 polynomials for $3\le k\le10$, $q\le34$, in the stated range. These integer tests use the original recurrence and no coefficient formula from this proof.
