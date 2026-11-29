# The roots of Bernoulli polynomials in the open unit disk

Let $a(n)$ count the zeros, with multiplicity, of the ordinary Bernoulli polynomial $B_n(z)$ with $|z|<1$. Then

$$a(n)=\begin{cases}3,&n\equiv1\pmod4,\\4,&\text{otherwise},\end{cases}\qquad n\ge18.$$

The cutoff is sharp: $a(17)=5$. Consequently $a(n)=a(n-4)$ for $n\ge22$, and not for $n=21$. These are the conjectures of Charles R. Greathouse IV and Colin Barker in Michel Lagneau's [OEIS A284849](https://oeis.org/A284849), with the corrections of Alper Ferudun. We also get Barker's complete rational generating function.

The asymptotic approach of Bernoulli polynomials to sine and cosine on compact subsets of the complex plane is classical: see Karl Dilcher, *Asymptotic behaviour of Bernoulli, Euler, and generalized Bernoulli polynomials*, J. Approx. Theory **49** (1987), 321–330; [Dilcher’s account and explicit estimate](https://math.nist.gov/~DLozier/SF21/SF21slides/Dilcher.pdf). We give the effective bound needed here directly. The strict boundary needs particular care in odd degree: $+1$ is an exact zero and the zero near $-1$ changes side with $n\bmod4$.

## Degrees 42 and up

Write $F_n(z)=(2\pi)^nB_n(z)/(2n!)$. For every $|z|\le11/10$ and $n\ge42$,

$$\left|F_n(z)+\cos(2\pi z-n\pi/2)\right|<1/8.\tag{1}$$

Indeed, integrate $e^{zt}/((e^t-1)t^n)$ on $|t|=3\pi$ and divide by $2\pi i$. Its residue at zero is $B_n(z)/n!$ by the generating function. The two other residues are $e^{2\pi iz}/(2\pi i)^n$ and $e^{-2\pi iz}/(-2\pi i)^n$. On this circle $|e^t-1|>1/2$: if $|\Re t|\ge1$ use the reverse triangle inequality, while otherwise $5\pi/2<|\Im t|\le3\pi$, where $\cos(\Im t)\le0$. Thus the left side of (1) is at most

$$3\pi\, e^{33\pi/10}(2/3)^n < 10\cdot3^{11}(2/3)^n < 1/8.$$

For the last inequality at $n=42$ one can check $80\cdot3^{11}2^{42}<3^{42}$.

Set $r=1/16$. For a complex number $z=x+iy$ at distance at least $r$ from every zero of $\sin(2\pi z)$, the sine has absolute value at least $1/8$. In fact

$$|\sin(2\pi z)|^2=\sin^2(2\pi x)+\sinh^2(2\pi y).$$

If $|y|\ge r/2$, use $|\sinh(2\pi y)|\ge2\pi|y|>1/8$; otherwise $x$ is at distance at least $r/2$ from the nearest half-integer, and $\sin(2\pi h)\ge4h$ for $0\le h\le1/4$. The same proof, translated by $1/4$, works for cosine.

Within $|z|<11/10$ the comparison function $-\cos(2\pi z-n\pi/2)$ has four zeros ($\pm1/4,\pm3/4$) for even $n$, and five ($-1,-1/2,0,1/2,1$) for odd $n$. Rouché's theorem on each radius-$r$ circle puts exactly one zero of $F_n$, counting multiplicity, in each disk. By (1) and the preceding lower bound there are no others in $|z|\le11/10$; centers outside this larger disk are more than $r$ away. Each of the isolated zeros is real by complex conjugation.

All four zeros in even degree are inside the unit circle. In odd degree $n\ge3$, the identities $B_n(1-z)=-B_n(z)$ and $B_n(z+1)-B_n(z)=nz^{n-1}$ give zeros at $0,1/2,1$, and $B_n(-1)=-n<0$. The zero near $-1/2$ is inside, and the one at $+1$ is excluded. When $n\equiv1\pmod4$ the comparison function is $-\sin(2\pi z)$, positive at $-1-r$; hence the fourth candidate zero lies to the left of $-1$. When $n\equiv3\pmod4$ the comparison function is $+\sin(2\pi z)$, positive at $-1+r$, so this zero is inside instead.

## Smaller degrees and generating function

The certificate [bernoulli_disk_284849.py](bernoulli_disk_284849.py) uses only Python's integer and rational arithmetic. It constructs $B_n$ from the Bernoulli recurrence, removes every exact factor $z-1$, and applies the following disk test. For a real polynomial $P$ of degree $d$ write $P^*(z)=z^dP(1/z)$. If its leading and constant coefficients are $a,b$ with $|a|>|b|$, replace it by $Q=(aP-bP^*)/z$. On $|z|=1$ one has $|P^*|=|P|$. Thus $Q$ is nonzero on the circle exactly when $P$ is; then Rouché gives $N(P)=1+N(Q)$ for the open-disk count. For $|a|<|b|$ reverse the polynomial first and use $N(P)=d-N(P^*)$ (here $b\ne0$). Every tested step is strict, and the final constant is nonzero; induction certifies that no boundary root was overlooked. Primitive integer coefficient lists keep the arithmetic small.

Run `python3 bernoulli_disk_284849.py`. It checks the polynomial of every degree $0$ through $63$, overlapping the analytic range. The values through $n=21$ are

$$0,1,2,2,3,3,4,4,5,5,6,6,7,5,6,6,5,5,4,4,4,3.$$

Writing $A(x)=\sum_{n\ge0}a(n)x^n$, the proved recurrence gives

$$(1-x^4)A(x)=x+2x^2+2x^3+3x^4+2\sum_{j=5}^{12}x^j-2x^{16}-2x^{18}-2x^{19}-x^{20}-2x^{21}.$$

This is the stated OEIS numerator over $(1-x)(1+x)(1+x^2)$.
