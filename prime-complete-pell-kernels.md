# A growing squarefree kernel for every pair in the window

For a positive integer $v$, write $\operatorname{sf}(v)$ for the unique squarefree $D$ with $v=D y^2$. Ken Clements' [A398139](https://oeis.org/A398139) and [A398140](https://oeis.org/A398140) ask about the last starts of prime-complete triples and quadruples. The following necessary conditions apply to **each pair of entries**, with no hypothesis on their individual prime supports.

Let $m$ be such a start, let $x,x+h$ be two members, and put $D=\operatorname{sf}(x(x+h))$. First suppose $h=1,2$, or $h=3$ and $3\mid x$. Then $D>1$. Let $\Delta$ be the discriminant of $\mathbb Q(\sqrt D)$; thus $D\le\Delta\le4D$. For $m\ge3$,

$$\log\log\log m < 1+\max(10^9,3\Delta).$$

In the remaining case, $h=3$ and $3\nmid x$, there is the stronger unconditional bound $D\gg P^{2/11}\gg(\log\log m)^{2/11}$ for large $m$, where $P$ is the largest prime dividing the window product. In particular **every fixed pair kernel occurs in effectively finitely many windows**. Along any unbounded sequence of such windows, even when the pair is chosen separately in each window,

$$\liminf \frac{\operatorname{sf}(x(x+h))}{\log\log\log m}\ \ge\ \frac1{12}.$$

This concerns primes appearing with **odd** exponent in the pair product. The primes occurring to even exponents need not come from any fixed alphabet. Clements already used the [Størmer–Lehmer Pell transformation and finite-rank enumeration](https://kenclements.substack.com/p/the-iota-forest-part-3). Here the fixed quantity in the finiteness assertion is one pair's quadratic field while the prime support of the whole window can change without bound. The threshold in the pointwise inequality is too large to serve as a practical search bound.

## Pell orbit and index

Write $x(x+h)=D y^2$. For $h=1$ put $X=2x+1$, $Y=2y$. For $h=2$ put $X=x+1$, $Y=y$. Then $X^2-DY^2=1$, with $X>1$ and $Y>0$, which also excludes $D=1$. Let $\eta=X_1+Y_1\sqrt D>1$ be the fundamental positive solution of the Pell equation in $\mathbb Z[\sqrt D]$. Then

$$X+Y\sqrt D=\eta^n,\qquad n\ge1.$$

Set $R=\log\eta$. We have $R>1$ because $X_1\ge2$, and the regulator bound of Hua, in [Lenstra, *Solving the Pell Equation*, p. 185](https://pub.math.leidenuniv.nl/~lenstrahw/PUBLICATIONS/2002a/art.pdf), gives $R<\sqrt D(\log(4D)+2)\le4D^2$.

Every rational prime below a prime ideal dividing $\eta^{2n}-1$ divides $2 D Y$. Indeed,

$$N_{\mathbb Q(\sqrt D)/\mathbb Q}(\eta^{2n}-1)
=-(\eta^n-\eta^{-n})^2=-4D Y^2.$$

Every such prime occurs in the window: the factors of $D y$ divide $x(x+h)$ and the window contains an even number. The algebraic parameterization and both exact signed norms ($-16x(x+1)$ and $-4x(x+2)$) are checked in [PrimeCompletePellOrbit.lean](PrimeCompletePellOrbit.lean) using Mathlib's theorem on nonnegative Pell solutions.

## An explicit bound on the Pell index

Let $P$ be the largest prime in the window and $B=\max(10^9,3\Delta)$. Suppose $2n\ge\exp(\exp B)$. The fundamental unit $\eta$ has degree two, norm one and is not a root of unity. [Bilu–Gun–Hong, Theorem 1.3](https://arxiv.org/pdf/2108.09857) gives a prime ideal dividing $\eta^{2n}-1$ whose underlying **rational prime**, by the norm identity, gives the bound

$$P\ \ge\ 2n\exp\!\left(\frac{\log(2n)}{5000\log\log(2n)}\right).$$

Writing $t=\log\log(2n)$ gives $t\ge10^9$, $t\ge3D$, and $e^t>5000t^2$. Hence the factor multiplying $2n$ is at least $e^t>100R$; here $R\le4D^2<t^2$. Thus $P>200nR$.

But $m\le x\le X<\eta^n$ and $k\le4$, so $\log(m+k)\le nR+\log5<3nR$. Prime completeness yields $\vartheta(P)\le \log\prod_{j=0}^{k-1}(m+j)<12nR$. Already $P>2n>100^4$, where the elementary Chebyshev bound is $\vartheta(P)\ge P/2$ (see [the checked bound](PrimeCompletePowerBudget.lean)). This contradiction proves $2n<\exp(\exp B)$.

Finally $m<\exp(nR)$, so $\log\log m< e^B+\log R<e^{B+1}$, proving the displayed claim. In fact $m<\exp(R\exp(\exp B)/2)$ gives an explicit finite search for fixed $D$ in the distance-one and distance-two cases.

If $h=3$ and $3\mid x$, apply the adjacent-pair argument to $x/3,(x+3)/3$. The squarefree kernel is unchanged because the product was divided by 9. Every prime in the norm still occurs in the original quadruple, and $m\le 3X<3\eta^n$, so $\log(m+k)<nR+\log7<3nR$. The same index cutoff follows. The factor 3 in the finite height now gives $\log\log m<e^B+\log(2R)<e^{B+1}$.

## The other endpoint pairs: one prime missing from all four entries

Now $h=3$, $m=x$, and $3\nmid x$. Write $x=A u^2$, $x+3=B v^2$ with $A,B$ squarefree. Here $\gcd(x,x+3)=1$, so $D=AB$ and $3\nmid B$. For a prime $q\nmid6AB$, let $\chi$ be its quadratic character. Two sets of signs suffice:

| Case | Choose these signs | Values forbidden when $q$ divides $x,x+1,x+2,x+3$, respectively |
| --- | --- | --- |
| $B\ne1$ | $\chi(3)=1,\ \chi(B)=-1,\ \chi(-A)=-1$ | $x+3=3,\ -x=1,\ x+3=1,\ -x=3\pmod q$ |
| $B=1$ | $\chi(3)=\chi(2)=-1,\ \chi(-A)=1$ | $x+3=3,\ x+3=2,\ -x=2,\ -x=3\pmod q$ |

Each entry of the last column contradicts the indicated character value of a square multiple. For example, in the first row $x+3=Bv^2$ and $-x=(-A)u^2$ cannot be nonzero squares. The entire exclusion on the original product is checked in [PrimeCompleteEndKernels.lean](PrimeCompleteEndKernels.lean).

Here is why one may choose $q$ with the stated signs. The positive squareclass of $B\ne1$ is independent of that of 3, since $B$ is squarefree and prime to 3; the negative squareclass of $-A$ is independent of the positive classes. In the second row 2 and 3 are independent and again $-A$ supplies a negative class. Specify the signs of a basis and extend to the classes generated by $-1,2,3$ and the prime factors of $AB$. By quadratic reciprocity these signs are realized on a reduced residue class modulo $24AB$: choose $q\bmod8$ for $-1,2$, and use the Chinese remainder theorem on the odd prime factors, with the reciprocity sign set by $q\bmod4$. Thus [Heath-Brown's least-prime bound, Theorem 6](https://doi.org/10.1112/plms/s3-64.2.265), yields such a $q\ll (24AB)^{5.5}$. Prime completeness forces $P<q$. This proves $D\gg P^{2/11}$; [Shorey–Tijdeman, Theorem 1 or its corollary](https://www.numdam.org/article/CM_1976__33_2_187_0.pdf), applied to the fixed block length, gives $P\gg\log\log m$. For effective finiteness alone, one can simply search the progression for its first prime and apply Størmer–Lehmer with $P<q$.

There is also a useful version for **any** pair $x<x+h$ in the window: the polynomial bound $D\gg P^{2/11}$ holds whenever $B=\operatorname{sf}(x+h)$ has a prime factor greater than 3. Such a prime cannot divide $A=\operatorname{sf}(x)$, since it would divide $h\le3$. Choose $\chi(2)=\chi(3)=\chi(A)=1$, $\chi(-1)=\chi(B)=-1$. If $q$ divides a member strictly preceding the upper endpoint, then the upper endpoint reduces to one of $1,2,3$, impossible for $Bv^2$. If $q$ divides any other member, the negative of the lower endpoint reduces to one of $1,2,3$, impossible for $(-A)u^2$. The same progression argument applies; here $AB/ D=\gcd(A,B)^2\le9$. This additional case does not require a Pell-index estimate.

These pair restrictions also control individual entries. For sufficiently large $m$, at most one member can have squarefree kernel below $\sqrt{(\log\log\log m)/13}$, since two would have a product kernel less than $(\log\log\log m)/13$. Moreover, at most **two** members can have squarefree kernel below $cP^{1/11}$ for a suitable absolute $c>0$. Indeed, if three did, compare the first with each later one: their product kernels are at most $c^2P^{2/11}$, so each later squarefree kernel must belong to $\{1,2,3,6\}$. The pair of later entries would then have product kernel at most 36, already excluded for large $m$. If the window contains no square multiple by $1,2,3,6$, at most **one** member can lie below the latter threshold.
