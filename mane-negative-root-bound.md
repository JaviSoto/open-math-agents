# A disk excluding all exterior roots of negative-index Fibonacci polynomials

[S. R. Mane, *Identically vanishing k-generalized Fibonacci polynomials*, v5 (26 October 2026), Conjecture 8.8](https://arxiv.org/pdf/2507.11596), asks for an upper bound for the complex roots at negative indices. We prove the stated strict inequality, and the universal upper bound in the corrected version of Conjecture 6.6, including its separate residue-zero branch.

Let $k\ge3$ and normalize the polynomial sequence by $F_1=1$, $F_{2-k}=\cdots=F_0=0$ and
$$F_n(x)=\sum_{j=1}^kx^{k-j}F_{n-j}(x) \qquad(n\in\mathbb Z).$$
For $n<0$ write $1-n=kq+r$, $0\le r<k$. Write $\zeta_{n,k}$ for the maximum of $|x|^k$ over the nonzero roots of a nonzero $F_n$, and set it to zero for an identically zero polynomial or when there are no nonzero roots.

**Theorem.** If $1\le r<k$ and $q\ge k+r+1$, then $\zeta_{n,k}<q/r$. For $r=0$ and $q\ge3$, one has $\zeta_{n,k}<q-1$. In particular $\zeta_{n,k}\le\lfloor |n|/k\rfloor$ for every $n<0$.

Mane records Ma and Zhang's exact finite range $\zeta=q/r$ for $r+1\le q\le k+r$, with strict inequality at $q=k+r+1$ (Prop. 8.7 and the paragraph after it). Conjecture 8.8 concerns **all** $q>k+r+1$. The earlier suggestion of equality for every $r=1$ was already corrected by Ma and Zhang; it is not needed for the universal upper bound.

### 1. Coefficients in a reciprocal variable

Put $\xi=x^k$. Solving the original recurrence backwards gives the formal power series
$$\sum_{t\ge0}F_{1-t}(x)z^t
=1+\frac{z^k(1-xz)}{1-(1+\xi)z^k+xz^{k+1}}.$$
Indeed, the original reverse denominator is $1+xz+\cdots+(xz)^{k-1}-z^k$ and the numerator is $1+xz+\cdots+(xz)^{k-1}$. For $q\ge1$ the coefficient sought is the coefficient of $z^{k(q-1)+r}$ after removing the displayed $z^k$. Expand the denominator as a geometric series. A term in its $\ell$th power taking $b$ copies of $-xz^{k+1}$ contributes exponent $k\ell+b$. The two numerator terms give $\ell=q-1-h$ and $b=r+kh$ or $b=r+kh-1$. Combining their binomial coefficients shows that for $\xi\ne-1$,
$$F_{1-kq-r}(x)=(-x)^r(1+\xi)^{q-1-r}\!
\sum_{h=0}^{\lfloor(q-r)/(k+1)\rfloor}
{q-h\choose r+kh}
\left(\frac{(-1)^k\xi}{(1+\xi)^{k+1}}\right)^h
\left(1+\frac{r+kh}{q-h}\xi\right). \tag{1}$$
The sum is empty if $q<r$. The boundary $r+kh=q-h$ is included: its last factor cancels the apparent negative power of $1+\xi$. Thus (1) is also a polynomial identity after clearing the denominator. All proposed exterior roots below satisfy $|\xi|>1$, so this canceled point causes no difficulty.

### 2. The fixed-point equation when $r>0$

Let $q\ge k+r+1$, $r\ge1$ and suppose some root has $|\xi|\ge q/r$. Set $y=-q/(r\xi)$, so $0<|y|\le1$. For each $h\ge1$ in (1) put
$$B_h(y)=\frac{\binom{q-h}{r+kh}}{\binom qr}
\left(\frac{(ry/q)^k}{(1-ry/q)^{k+1}}\right)^h,
\qquad c_h=\frac{(r+kh)q}{r(q-h)}.$$
These functions have nonnegative Taylor coefficients and no pole in the closed unit disk. With the $h=0$ term separated, (1) gives
$$y=G(y):=1+\frac{\sum_h(c_h-1)B_h(y)}{1+\sum_h B_h(y)}. \tag{2}$$
We show that the denominator is nonzero and that $|G'|<1$ throughout the disk. Then there is at most one fixed point there (integrate $G'$ along a chord); real coefficients imply that such a point must be real. On $[-1,1]$, $G(y)-y$ is strictly decreasing and $G(1)-1>0$: the summand $h=1$ exists, $c_1>1$, and $B_1(1)>0$. This excludes even a real fixed point.

### 3. The derivative estimate

Set $A_h=r^{kh}r!/(r+kh)!$. Throughout $|y|\le1$, the four quantities
$$|B_h|,\quad (c_h-1)|B_h|,\quad |B'_h|,\quad(c_h-1)|B'_h|$$
are at most, respectively,
$$ A_h,\quad \frac{kh}{r}A_h,\quad khA_h,\quad\frac{k^2h^2}{r}A_h. \tag{3}$$
To verify all four inequalities it suffices to check the last one at $y=1$. In fact $B'_h(1)/B_h(1)=h(kq+r)/(q-r)\ge kh$, $c_h-1=h(kq+r)/(r(q-h))\ge kh/r$, and the Taylor coefficients are nonnegative. Writing the factorials as products, the exact correction factor in the last bound is
$$\frac{(c_h-1)B'_h(1)}{(k^2h^2/r)A_h}
= \frac{(1+r/(kq))^2}{(1-r/q)(1-h/q)}
\frac{\prod_{j=0}^{(k+1)h-1}(1-j/(q-r))}
{\prod_{s=0}^{h-1}(1-s/q)}. \tag{4}$$
Match $j=(k+1)s$ against each denominator factor indexed by $s$; the quotient is at most one. In the last block $j=(k+1)(h-1)+v$, three unused indices $v=1,k-1,k$ are distinct. The first has $j\ge h$, the second $j\ge r$, canceling the other two denominator factors. The last has $j\ge2$, and $(1-2/q)(1+1/q)^2\le1$; this absorbs $(1+r/(kq))^2$. All factors are nonnegative by the range of $h$. This proves (3).

Let $a=A_1$ and $b=1/27$. The elementary bounds we need are
$$a\le2/15,\qquad (k^2/r)a\le3/5,\qquad A_{h+1}/A_h\le b\quad(h\ge1). \tag{5}$$
For fixed $k$, both $a$ and $a/r$ increase on $1\le r\le k-1$: the logarithmic derivative of $a/r$ multiplied by $r$ equals $\sum_{j=1}^k j/(r+j)-1\ge k(k+1)/(2(2k-1))-1\ge0$. At $r=k-1$, the ratio of the new $a$ at order $k+1$ to the old one at order $k$ is $(1+1/(k-1))^k\, k/(4k+2)$. The first factor decreases in $k$ and is at most $27/8$ (differentiate $(t+1)\log(1+1/t)$). Even after multiplying by the ratio of $k^2/(k-1)$, which is $(1+1/k)^2(1-1/k)\le32/27$, the result is less than one. This proves the first two bounds by evaluating $k=3$, $r=2$. Finally $A_{h+1}/A_h\le ((k-1)/(2k))^k$, which is $\le1/27$ for $k=3,4$ directly, and $\le1/32$ for $k\ge5$.

Write $d=1-a/(1-b)>0$. The geometric sums with weights $1,h,h^2$ give $\sum A_h\le a/(1-b)$, $\sum hA_h\le a/(1-b)^2$, $\sum h^2A_h\le a(1+b)/(1-b)^3$. Hence the denominator in (2) has modulus at least $d$. Differentiating (2) and applying (3) now gives
$$|G'(y)|\le \frac{k^2a}{r}\left(\frac{1+b}{(1-b)^3d}+
\frac{a}{(1-b)^4d^2}\right)
\le \frac{3960657}{4239872}<1,$$
using (5). The fixed-point argument proves the strict bound.

### 4. The branch $r=0$ and small $q$

Now let $r=0$, $q\ge3$ and suppose $|\xi|\ge q-1$. Use $y=-(q-1)/\xi$. After division by $(1+\xi)^{q-1}$ the constant term of (1) is $1$; the absolute value of the $h$th contribution, $h\ge1$, is at most
$$D_h=\binom{q-h}{kh}
\left(\frac{q-1}{(q-2)^{k+1}}\right)^h
\left(1+\frac{(q-1)kh}{q-h}\right).$$
Indeed the two numerator powers of $y$ are $kh$ and $kh-1$, both nonnegative. For $h=1$, divide the falling factorial by $(q-2)^k$. The factor remaining after pulling out $(k+1)/k!$ is bounded by $(1+t)^2(1-t)\le32/27$ for $t=1/(q-2)$: the other $k-3$ factors are at most one. Thus $D_1\le64/81$. For $h\ge2$ we have $q\ge (k+1)h\ge8$ and
$$D_h\le (7/6)^h\,\frac{1+(k+1)h}{(kh)!}
\le (7/6)^h\,\frac{1+4h}{(3h)!}.$$
Here $q-h\le q-2$ bounds the factors in the falling factorial, and $(q-1)/(q-h)\le(k+1)/k$. The last expression decreases with $k$ before substituting $k=3$, since increasing $k$ contributes $h$ new factorial factors and less than doubles the numerator. The resulting majorant at $h=2$ is $49/2880$; successive ratios are smaller than $1/100$. So $\sum D_h\le 64/81+(49/2880)(100/99)<1$. The constant term cannot be canceled. This proves the residue-zero claim.

For $r\ge1$, (1) has only the $h=0$ term when $r\le q\le k+r$. If $q=r$ this is a monomial, and otherwise its only possible nonzero root parameters are $\xi=-1,-q/r$. The identically zero case $q<r$ and the initial zero polynomial indices $q=0$ contribute none. Finally for $r=0$, $q=1,2$, (1) gives $(1+\xi)^{q-1}$. Combining the cases gives Mane's universal upper bound since $\lfloor |n|/k\rfloor=q$ for $r>0$ and $q-1$ for $r=0$.

### Independent finite check

Run `python3 mane_negative_root_check.py`. The [script](mane_negative_root_check.py) constructs $F_{1-t}(x)$ from the original backward recurrence, groups powers of $x$ into powers of $\xi$, and applies the integer Schur disk test after rescaling the radius. It verifies strict inclusion for 1,260 polynomials, covering every applicable residue for $3\le k\le10$ and $q\le34$. No approximations to complex roots enter this check. The uniform claims above follow from the argument, independently of that finite calculation.
