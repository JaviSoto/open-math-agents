# A radical–size tradeoff for every entry of a prime-complete window

Let $m,m+1,\dots,m+k-1$ be a prime-complete triple or quadruple: all primes up to the largest prime factor $P$ of their product occur. For any entry $z$, let $R=\operatorname{rad}(6z)$, the product of the different primes in $6z$. There are absolute constants $C,c>0$ such that, for sufficiently large $P$,

$$P\ \le\ C\log z\,\exp\!\left(-\frac{c\log P}{\log R+\log\log P}\right).\tag{1}$$

This is unconditional and uniform in the prime divisors of $z$. In particular:

* If a sequence of windows has one entry satisfying $\log\operatorname{rad}(z)=o(\log P)$, then $P=o(\log z)$ along that sequence as $P\to\infty$. The prime alphabet may vary at every start.
* If $P\ge\lambda\log m$ for any fixed $\lambda>0$, **each** entry has radical at least $P^{c(\lambda)}$ for large $P$. This follows by taking logarithms in (1), using $\log z\sim\log m$.
* For a fixed prime alphabet $S$ of any one entry, (1) gives $P\ll_S\log z\exp(-c_S\log\log z/\log\log\log z)$. If $P\le\sqrt{\log z}$ the bound is immediate; otherwise $\log P\asymp\log\log z$ by the basic estimate below.

These constraints address the two maximum-start conjectures of Ken Clements ([A398139](https://oeis.org/A398139), [A398140](https://oeis.org/A398140)). They do not determine either maximum. The earlier [fixed-alphabet result](prime-complete-mixed-support.md) gave a qualitative little-$o$ estimate. The key here is a common factor 5 in many tested exponents: it forces all their offsets to agree. A least-prime estimate for an abelian subgroup keeps the cost of each test linear in its exponent.

There is also an unconditional finiteness application: **every fixed geometric progression $A b^n$ meets the set of entries of these windows only effectively finitely often**. Here $A\ge1$, $b\ge2$, and all positions and exponents are allowed. The argument below does not require the quantitative form of (1).

## A uniform one-exponent test

Write $z=m+i$ and $J=\{|i-h|:0\le h<k,\ h\ne i\}\subseteq\{1,2,3\}$. A prime dividing the window but not $z$ puts $z$ in one of the classes $\pm j$ with $j\in J$. We prove: for any $H>1$ with $\gcd(H,6)=1$, if $z/j$ is not a rational $H$-th power for every $j\in J$, then

$$\log P\ \le\ C_0 H(\log R+\log H)\tag{2}$$

for an absolute $C_0$. Let $K=\mathbb Q(\zeta_H)$ and take

$$L=K(z^{1/H},2^{1/H},3^{1/H},\sqrt R).$$

This is a Galois extension of $\mathbb Q$ whose subgroup $A=\operatorname{Gal}(L/K)$ is abelian of exponent dividing $2H$. Its degree over $\mathbb Q$ is at most $2\varphi(H)H^3$. Only primes dividing $6Hz$ can ramify, by the discriminants of the defining binomials and the cyclotomic field. All primes dividing $6z$ actually ramify in $\mathbb Q(\sqrt R)$: $R$ is squarefree and even. Thus an unramified prime of $L$ is prime to $6z$, including when the valuation of $z$ there is divisible by $H$.

No positive rational that is not an $H$-th power becomes one in $K$. Indeed, if an $H$-th root lies in $K$, the positive real root belongs to $K$ since $\mu_H\subset K$. Its real subfield generated over $\mathbb Q$ is Galois because $K/\mathbb Q$ is abelian. All its embeddings are then real, and the binomial of odd degree $H$ has just one real root. The root is rational.

Apply [Kummer duality](https://websites.math.leidenuniv.nl/algebra/Lenstra-Radical.pdf) over $K$ to the classes of $z,2,3$. For each $j$ the characters trivial on $z/j$ form a subgroup of index at least 5, since its nontrivial order divides $H$. The union of at most three such subgroups cannot contain all characters. Lift one outside the union to $\sigma\in A$ (the restriction to the Kummer subextension is surjective). An unramified prime with Frobenius conjugate to $\sigma$ splits in $K$, and $z/j$ is not an $H$-th power in its residue field $\mathbb F_q$ for any $j$: the Frobenius permutation has no fixed root of the corresponding binomial. None of these roots coalesce modulo $q$, since $q$ is prime to $Hz$ and $6$. Here primes dividing $H$ ramify in $K$ since $H$ is odd. As $-1$ is an $H$-th power, $q$ cannot divide the window. Hence $P<q$.

To bound $q$, write $d_E$ for the absolute discriminant of a number field $E$. The Galois case of [Serre, §1.4, Proposition 6](https://www.numdam.org/item/10.1007/BF02698692.pdf) gives

$$\log (d_L^{1/[L:\mathbb Q]})\le \log[L:\mathbb Q]+\sum_{p\mid 6Hz}\log p\ll \log R+\log H.$$

Let $\chi$ be any character of $A$, of order $t\mid 2H$, and $E=L^{\ker\chi}$. The $\varphi(t)$ faithful characters of the cyclic group $\operatorname{Gal}(E/K)$ have the same finite conductor $\mathfrak f_\chi$: they have the same kernel on each group of local units. The [conductor–discriminant formula](https://kconrad.math.uconn.edu/blurbs/gradnumthy/cfthistory.pdf) and the discriminant tower formula give

$$\begin{aligned}
\varphi(t)\log N_{K/\mathbb Q}\mathfrak f_\chi
&\le\log d_E\\
&\le [K:\mathbb Q]t\log(d_L^{1/[L:\mathbb Q]}).
\end{aligned}$$

Here $[K:\mathbb Q]t/\varphi(t)\le 2H$, by the Euler product for $t/\varphi(t)$ and $t\mid2H$. Thus the log of the maximum conductor norm $\mathcal Q$ is $O(H(\log R+\log H))$. The same bound holds for $\log d_K$ and $[K:\mathbb Q]\log[K:\mathbb Q]$. Apply [Thorner–Zaman, Theorem 1.1](https://msp.org/ant/2017/11-5/ant-v11-n5-p04-s.pdf) to the conjugacy class of $\sigma$ and the abelian subgroup $A$ meeting it. Their upper bound for the least unramified prime is

$$q\ll d_K^{694}\mathcal Q^{521}+d_K^{232}\mathcal Q^{367}[K:\mathbb Q]^{290[K:\mathbb Q]}.$$

Taking logs proves (2). In particular the discriminant of the *full* Kummer extension is not being substituted for the much smaller maximal individual conductor.

## Several primes with the same offset

By prime completeness, $\vartheta(P)\le k\log(m+k)$; hence $P\ll\log z$ for sufficiently large $P$. Put $T=\eta\log P/(\log R+\log\log P)$, with a sufficiently small absolute $\eta>0$. Bounded $T$ is already covered by this elementary estimate. Otherwise for every prime $T/2<\ell\le T$ we may take $H=5\ell$ in (2); its right side is strictly smaller than $\log P$. Consequently for each $\ell$ there is a $j\in J$ for which $z/j$ is an integer $(5\ell)$-th power. A rational $H$-th power here is integral: the denominator of the reduced fraction $z/j$ divides $j\le3$ and cannot be a nontrivial $H$-th power.

The offset $j$ is the same for all $\ell$, since the ratio of two different members of $\{1,2,3\}$ is not a rational fifth power (read the valuations at 2 and 3). Put $M=\prod_{T/2<\ell\le T}\ell$. Taking prime valuations of $z/j$ now gives $z=j y^{5M}$. For large $T$ the prime number theorem gives $M\ge e^{T/3}$. The different offsets cannot be assigned independently to the primes in this product.

For this $j$ choose a fixed positive-density set of primes $q$ splitting in $\mathbb Q(\zeta_5)$, for which none of $j'/j$ with $j'\in\{1,2,3\}\setminus\{j\}$ is a fifth power modulo $q$. These classes exist by the same union-of-proper-subgroups argument in the **fixed** field $\mathbb Q(\zeta_5,2^{1/5},3^{1/5})$. By the [Chebotarev density theorem](https://numdam.org/articles/10.1007/BF02698692/) and partial summation their log weight up to $P$ is at least $\delta P$ for large $P$, with $\delta>0$ independent of $j$.

Remove primes dividing $6z$; their total weight is at most $\log R\le \eta\log P/T$. Also remove $q\equiv1\pmod\ell$ for any prime $T/2<\ell\le T$. The [Montgomery–Vaughan Brun–Titchmarsh inequality](https://doi.org/10.1112/S0025579300004708) gives log weight at most $4P/(\ell-1)$ in each such progression since $\ell\le\sqrt P$. The sum of $1/(\ell-1)$ on this dyadic interval is $O(1/\log T)$, using $\pi(T)\ll T/\log T$. At least $\delta P/2$ log weight remains when $T,P$ are large.

Each retained $q$ divides the window; since $q\nmid z$ and $z/j$ is a fifth power, the fixed residue test forces $z\equiv\pm j\pmod q$. Thus $y^{5M}\equiv\pm1$. Now $M$ is coprime to $q-1$, so $y^{10}\equiv1$. We have $y>1$ for large windows, and the distinct retained primes give

$$\delta P/2\le\log(y^{10}-1)<10\log y\le 2\log z/M.$$

Substitute $M\ge e^{T/3}$ to obtain (1).

## Finite intersection with every fixed geometric progression

Fix $A,b$ and one position of $z=A b^n$. For each offset $j\in J$ put $a_p=v_p(A/j)$ and $b_p=v_p(b)$; only the finite set of primes dividing $6Ab$ matters. If these two vectors are not proportional, choose a nonzero minor $a_p b_q-a_q b_p$ and a prime $\ell_j\ge5$ not dividing it. If $z/j$ were an $\ell_j$-th power, then $a_p+n b_p$ and $a_q+n b_q$ would both be divisible by $\ell_j$, contradicting the choice. Do this for every nonproportional offset and take $H$ to be 5 times the product of the chosen primes. For sufficiently large $P$, (2) gives an $H$-th-power offset since $R\mid 6Ab$; it must therefore be a proportional offset.

Write $g=\gcd_p b_p>0$ and $c=\prod p^{b_p/g}$, so $b=c^g$. At a proportional offset the primitive integer vector $(b_p/g)_p$ has an integral Bézout combination equal to 1, hence $(a_p)_p=s(b_p/g)_p$ for some **integer** $s$. Thus $z=j c^{gn+s}$. For large $n$ the exponent $v=gn+s$ is positive. At least one of $z-j,z+j$ is an actual window entry, and hence $c^v-1$ or $c^v+1$ divides the window product. By [Bang–Zsigmondy](https://doi.org/10.1017/S1446788715000269) (use exponent $v$ or $2v$), $P>v$ for $v>6$. But $\log z\sim v\log c$ and (1), or the previous qualitative fixed-support theorem, gives $P=o(\log z)$. This contradiction excludes all large $n$.

Effectivity need not rely on a numerical density threshold. Enumerate all exponent records on the fixed alphabet modulo $H$; for each nonanchor record search for a separating prime, as in the [Kummer argument](prime-complete-mixed-support.md). For bounded $P$, Størmer–Lehmer gives a finite computation. For the finitely many proportional offsets, the explicit [Bilu–Gun–Hong bound, §9, (9.1)](https://arxiv.org/pdf/2108.09857) gives $P\ge v\exp(\log v/(2000\log\log v))$ for $v\ge \exp(10^6)$ in either neighbor, while the elementary primorial estimate gives $P\le C_{j,c}v$ with computable $C_{j,c}$. These are effectively inconsistent beyond a fixed $v$.

[PrimeCompleteAlignedPowers.lean](PrimeCompleteAlignedPowers.lean) verifies the unique offset, the product of the exponents, the tenth-power conclusion in the prime field, and divisibility of every valuation minor directly from $A b^n=j y^H$. The analytic and algebraic-number-theory estimates in this argument use the stated published theorems; they have not been formalized here.
