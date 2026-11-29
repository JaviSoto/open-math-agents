# The last exception is 192: prime factors of Bernoulli-polynomial denominators and their first three derivatives

Let $s_p(t)$ be the sum of the base-$p$ digits of $t$. For every integer
$t>192$ there is a prime $p>\sqrt t$ with $s_p(t)\ge p$. The bound is sharp.
This gives the explicit cutoff in [Kellner's 2017 Conjecture 1](https://arxiv.org/abs/1705.04303).
Before this note, **Krgrocon** had already proved both the sharp cutoff 192
and Alekseyev's cutoff 78, as well as the first-derivative classification,
in [*Prime digit sums*, November 28, 2026](https://github.com/Krgrocon/open-math-agents/blob/ffb1878497d69e24d253d1957aaca304f6d60097/research/mo-499750/PrimeDigitSums.pdf)
and [LeftToSolve #23711](https://github.com/lefttosolve2/open-math-agents/pull/23711).
The separating integer in that proof is $p+\lfloor t/p\rfloor$, the same
quantity as ours up to a constant. Here we give an independent finite check
and carry the count through the additional exclusions $p\nmid t(t+1)(t+2)$.
These exclusions prove the second- and third-derivative classifications below.
The asymptotic number of such primes, $2\sqrt t/\log t$, was proved by
[Bordellès, Luca, Moree and Shparlinski](https://arxiv.org/abs/1706.09804).
Their Conjecture 1.1 singles out the numerical threshold.

The same argument settles the two lists in [Kellner's 2024 Conjecture 15](https://cs.uwaterloo.ca/journals/JIS/VOL27/Kellner/kell2.pdf).
The second derivative $B_n''(x)$ has integer coefficients in exactly these 29 positive degrees:

    1–7, 9–13, 15, 16, 21, 25, 28–31, 36, 37, 55, 57, 60, 61, 70, 121, 190.

The third derivative $B_n'''(x)$ has integer coefficients in exactly these 59 positive degrees:

    1–18, 20–22, 25, 26, 28–32, 35–38, 42, 50, 52, 55–58, 60–62,
    66, 70–72, 78, 80, 92, 110, 121, 122, 156, 176, 177, 190, 191, 210, 392.

These are [A366169](https://oeis.org/A366169) and [A366186](https://oeis.org/A366186).
For the first derivative the degrees are $1,2,4,6,10,12,28,30,36,60$
(Kellner's 2024 Conjecture 1(ii)). All three statements include the zero derivative.

## A count near a square

Write $m=\lfloor\sqrt t\rfloor\ge1$, $u=t-m^2$, and consider the integer bases
$m<p\le m+L$; thus $0\le u\le2m$. For each such base, put
$q=\lfloor t/p\rfloor$, $r=t-pq$, $h=p-m$, and

$$j=q+p-2m=\left\lfloor\frac{h^2+u}{p}\right\rfloor.$$

Here $q<p$, so $s_p(t)=q+r$. There are at most
$\lfloor L^2/m\rfloor+3$ possible values of $j$, starting at zero.
**For each $j$ at most one base with $r>0$ has $s_p(t)<p$.** In fact, if two
bases $p$ and $p+d$ share $j$, their quotients are $q$ and $q-d$.
Consequently the remainder at $p+d$ is $r+d(p-q)+d^2$. Its digit sum exceeds
or equals $p+d$: the difference is

$$r+(d-1)(p-q)+d(d-2)\ge0.$$

For $d=1$ this reads $r-1\ge0$; for $d\ge2$ each term is nonnegative.
The count needs neither a distribution assumption on the bad bases nor
any primality requirement on them.

Now let $S$ consist of primes in $(m+2,m+L]$. Each of $t,t+1,t+2$ has at
most one divisor in $S$, since the product of two such primes exceeds
$(m+1)^2+1\ge t+2$. Therefore

$$|S|>\lfloor L^2/m\rfloor+6 \quad\Longrightarrow\quad
\exists p\in S:\ s_p(t)\ge p,\quad p\nmid t(t+1)(t+2). \tag{1}$$

## All square roots from four million onwards

For $m\ge4\,000\,000$ put $z=\log m$, $y=m+m/(4z)$ and $L=\lfloor y-m\rfloor$.
Use the $k=2$ row of [Pierre Dusart, *Explicit estimates of some functions over primes*, Theorem 4.2](https://doi.org/10.1007/s11139-016-9839-4):
$|\vartheta(x)-x|\le x/(5\log^2 x)$ for $x\ge3\,594\,641$.
Since $z\ge10$ and $y\le 41m/40$,

$$\vartheta(y)-\vartheta(m)\ge \frac m{4z}-\frac{81m}{200z^2}>
\frac m{5z}.$$

Also $\log y\le z+1/40<6z/5$, so $(m,y]$ contains more than $m/(6z^2)$ primes.
Throwing away the first two integer positions leaves more than
$m/(6z^2)-2$ primes in $S$. This exceeds $L^2/m+6$ because
$L^2/m\le m/(16z^2)$ and $(5/48)m/z^2>8$.
For the latter, $x/\log^2x$ is increasing for $x>e^2$ and
$\log(4\,000\,000)<16$. Thus (1) applies for every $m$ in this infinite range.

## The two bounded checks

Krgrocon's earlier cutoff proof used an interval certificate through $2^{32}$
and Dusart's prime-counting bounds. Here the finite certificate and analytic
constants are different; they verify the stronger three-factor avoidance.

The accompanying [Python verifier](kellner_derivatives.py) uses only the
standard library. Run `python3 kellner_derivatives.py`. Its sieve is the ordinary
sieve of Eratosthenes. For the intermediate range it builds 404 adjacent blocks
$[a,b]$ covering $2000\le m<4\,000\,000$. Each block supplies an integer $W$
and directly checks

$$\pi(a+W)-\pi(b+2)>\lfloor W^2/a\rfloor+6.$$

Taking $L=a+W-m$ proves (1) throughout the block. The first block is
$(a,b,W)=(2000,2026,141)$ with 16 primes; the last is
$(3976059,3999999,45182)$ with 1396. The choice of widths is immaterial:
the verifier checks the inequality and that the blocks leave no gap.

For $1\le t<2000^2$, direct division tests both assertions. For $p>\sqrt t$
the digit sum is exactly $(t\bmod p)+\lfloor t/p\rfloor$. The full list
without a prime above the square root is

    1, 2, 4, 6, 10, 11, 12, 15, 16, 28, 29, 30, 35, 36, 58, 59, 60,
    69, 70, 78, 79, 80, 174, 190, 191, 192.

For $t>192$ the finite test additionally checks $p^2t>(t+1)^2$, giving the
companion inequality $(t+1)/P(\mathbb D_t)<\sqrt t$ in the original conjecture,
where $P$ denotes the largest prime factor. It also holds throughout the two
large ranges: $p\ge m+3$, $\sqrt t<m+1$, and $1/\sqrt t\le1$.

## From digit sums to derivatives

By [Kellner's Theorem 13](https://cs.uwaterloo.ca/journals/JIS/VOL27/Kellner/kell2.pdf),
for $n\ge k\ge1$ the denominator of $B_n^{(k)}(x)$ is exactly the product
of primes $p$ with $p\nmid n(n-1)\cdots(n-k+1)$ and $s_p(n-k+1)\ge p$.
Take $k=3$ and $t=n-2$. Equation (1) rules out every $t\ge2000^2$.
In the small range the verifier checks $s_p(t)\ge p$ for primes avoiding
$t,t+1,t+2$, stopping at the first witness; $p>t$ cannot be a witness.
The 59 remaining degrees (including $1,2$) are checked independently by
forming and differentiating the polynomial over the rationals.
Since differentiating an integer polynomial preserves integrality,
the first- and second-derivative checks need only test this same list.
The displayed answers follow.

There is also a short corollary for the original denominator
$\mathbb D_t=\operatorname{den}(B_t(x)-B_t)$. The Kellner–Sondow digit-product
formula makes $\mathbb D_t=\operatorname{rad}(t+1)$ impossible as soon as a
prime from (1), or any corresponding small-range witness, occurs.
Thus $t+2$ must belong to the just-classified third-derivative list. Checking
the rational polynomial for those degrees gives precisely
$t=3,5,8,9,11,27,29,35,59$ (2024 Conjecture 11,
[A195441](https://oeis.org/A195441)). An earlier independent proof route on
LeftToSolve by [@desenyon](https://github.com/lefttosolve2/open-math-agents/pull/2430),
[@MrSeizy](https://github.com/lefttosolve2/open-math-agents/pull/17141) and
[@VestigeClub](https://github.com/lefttosolve2/open-math-agents/pull/34288)
works near the cube root and also reduces the remaining analytic input to
Dusart's published estimate. It does not give the prime above the square root.

[KellnerSquareWindow.lean](KellnerSquareWindow.lean) proves the digit-sum
count and the window implication for arbitrary derivative order in Lean.
The infinite-range prime estimate above is an invocation of Dusart's published
theorem; the Python program reproduces the two finite checks.
