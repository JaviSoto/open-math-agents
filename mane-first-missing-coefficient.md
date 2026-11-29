# First missing interior coefficient of an odd-order Fibonacci polynomial

For every odd $k\ge3$, the first negative-index polynomial with a missing interior coefficient is
$$F_{1-k(k+2),k}(x),\qquad |n|=k^2+2k-1.$$
Here “interior” refers to the coefficient list after factoring out the lowest monomial and writing the remaining polynomial in $\xi=x^k$. Powers omitted merely by this $k$-fold symmetry do not count. For instance, the first tribonacci example is $F_{-14,3}(x)=x^{12}+4x^9+3x^6+1$, missing $x^3$.

[S. R. Mane, v5, p. 23, Proposition 8.2](https://arxiv.org/pdf/2507.11596) already proves that the coefficient of $x^k$ vanishes at this index. The numerical first-index suggestion in the very next remark, $k^2+k-2$, is different. The proof below establishes minimality for all odd orders and gives a family of further interior zeros for composite orders.

**Coefficients from the original recurrence.** Use $F_1=1$, $F_{2-k}=\cdots=F_0=0$ and $F_n=\sum_{j=1}^kx^{k-j}F_{n-j}$. Inverting the recurrence and subtracting its initial term gives
$$\sum_{t\ge k} F_{1-t}(x)z^{t-k}
=\frac1{1+xz+\cdots+(xz)^{k-1}-z^k}
=\sum_{L\ge1}z^{k(L-1)}
   \frac{(1-xz)^L}{(1-(xz)^k)^L}.$$
Write $t=kq+r$, $0\le r<k$. The coefficient of $x^{r+ks}$ can come only from $L=q-s\ge1$. Its exact value is
$$(-1)^r\sum_{j=0}^{\min(s,\lfloor(L-r)/k\rfloor)}
(-1)^j {L\choose r+kj}{L+s-j-1\choose s-j}. \tag{1}$$
If $L<r$ the sum is empty; hence those higher powers are outside the polynomial's degree. If $L\ge r$ the $j=0$ term is present.

**First hole.** If $q\le k+1$, a second summand requires $s\ge1$ and $q-s=L\ge r+k$. The only possibility is $q=k+1$, $r=0$, $s=1$, $L=k$. The two terms then give $k-1\ne0$. Every earlier nonvanishing polynomial therefore has no gap. At $q=k+2,r=0,s=1$ the two terms give $(k+1)-\binom{k+1}{k}=0$, as in Mane's proposition. For the adjacent powers, $s=0$ gives $1$ and $s=2$ gives $\binom{k+1}{2}-k>0$, confirming that the missing power is interior. This also shows that the smaller expression in Remark 8.3 fails for every odd $k$, rather than just in a small example.

**Two-summand classification.** Whenever $r+k\le L<r+2k$ and $s\ge1$, there are exactly two terms in (1). They cancel if and only if
$$s\left(\binom L{r+k}-\binom Lr\right)=(L-1)\binom Lr. \tag{2}$$
For fixed $L,r,k$ there is at most one such $s$, obtained by the indicated division when its denominator is positive and the division is exact. This test recovers, for example, the missing $x^7$ at $k=5,n=-66$ by taking $r=2,L=12,s=1$.

In particular set $0\le r\le k-2$ and $L=2r+k+1$. Complementing a subset gives $\binom L{r+k}=\binom L{r+1}$, so (2) reduces to $s=(2r+k)(r+1)/k$. It is integral exactly when $k\mid r(r+1)$. For each such $r$ the index $n=1-k(L+s)-r$ therefore has zero coefficient at $x^{r+ks}$. It is interior: the lowest coefficient ($s'=0$ at the same $q=L+s$) is nonzero, and for $s'=q-\max(1,r)$ the corresponding $L'=\max(1,r)<r+k$ gives just one nonzero summand. Among $0\le r<k$ there are $2^{\omega(k)}$ solutions of $k\mid r(r+1)$, one choice of $0$ or $-1$ at each full prime power of $k$ by the Chinese remainder theorem. Omitting $r=k-1$ and the first-hole case $r=0$ leaves $2^{\omega(k)}-2$ further, distinct missing-coefficient examples at that order.
