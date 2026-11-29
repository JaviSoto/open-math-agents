# Exact local heights of Bacher's Bernoulli quotient

For even $N\ge2$ write $A_N=|\operatorname{num}(B_N/N)|$ and $Q(N)=\gcd(N-1,A_N)$, the quotient behind [A092291](https://oeis.org/A092291). Each prime has a finite upper bound on its multiplicity in $Q$, even as $N$ runs to infinity. We identify the exact bounds on all residue classes in terms of nonzero algebraic numbers, express their sum by a cyclotomic class number, and exclude square divisors for all $N<954\,619\,015\,594\,109\,854\,168$.

## The branch formula

Fix an odd prime $p$ and the Teichmüller character $\omega$ of its nonzero residues: $\omega(u)$ is the unique $(p-1)$st root of unity in $\mathbb Z_p$ congruent to $u$ modulo $p$. Set $\delta_{p,0}=0$. For even $2\le\ell\le p-3$ put

$$ X_{p,\ell} = B_{1,\omega^{\ell-1}}
=\frac1p\sum_{u=1}^{p-1}u\,\omega(u)^{\ell-1},
\qquad \delta_{p,\ell}=v_p(X_{p,\ell}). $$

These numbers are $p$-integral: the numerator of the displayed sum reduces to $\sum u^\ell=0$ in $\mathbb F_p$. They are all nonzero by the [relative class-number formula, Theorem 5.1](https://sites.lsa.umich.edu/kartikp/wp-content/uploads/sites/1326/2024/07/L5.pdf).

**Theorem 1.** If $\ell$ is the least nonnegative residue of $N$ modulo $p-1$, then

$$v_p(Q(N))=\min\{v_p(N-1),\,\delta_{p,\ell}\}.$$

On every nonzero branch $\ell$, all exponents $a=0,\ldots,\delta_{p,\ell}$ occur. For $1\le a\le\delta_{p,\ell}$ the first index on the branch with $p^a\mid Q(N)$ is **exactly** $1+(\ell-1)p^a$, and its valuation is exactly $a$.

**Proof.** The zero branch is excluded by von Staudt–Clausen whenever $p\mid N-1$. It is enough on a nonzero branch to test a positive $a$ with $p^a\mid N-1$. Put $n_j=1+(\ell-1)p^j$. For $j\ge a$, $n_j$ and $N$ agree modulo both $p-1$ and $p^{a-1}$, hence modulo $\varphi(p^a)$. The [Kummer congruence (3.1)](https://arxiv.org/pdf/math/0410297#page=4) identifies, modulo $p^a$, the two Euler-adjusted divided Bernoulli numbers $(1-p^{n-1})B_n/n$ at these indices. The Euler factor is a unit.

We record the normalization of the limit. Faulhaber's identity gives, for even $n\ge2$ and $h\ge1$,

$$p^{-h}\sum_{0\le u<p^h}u^n
= B_n+\sum_{t=1}^n {n\choose t}\frac{B_{n-t}}{t+1}p^{ht}.$$

The error has valuation at least $h-1$, uniformly in $n$: Bernoulli numbers have $p$-adic valuation at least $-1$ when nonzero, and $ht-v_p(t+1)\ge h$ for $p$ odd. Removing the multiples of $p$ subtracts $p^{n-1}$ times the formula with $h-1$ in place of $h$; for $h\ge2$ the resulting unit average differs from $(1-p^{n-1})B_n$ by valuation at least $h-1$. With $h$ fixed and $j\to\infty$, $u^{n_j}\to u\,\omega(u)^{\ell-1}$ on the units. For $1\le v<p$,

$$p^{-h}\sum_{\substack{0\le u<p^h\\u\equiv v\bmod p}}u
=v/p+(p^{h-1}-1)/2.$$

The constant term cancels on summing against the nontrivial character $\omega^{\ell-1}$. The limiting unit average is therefore exactly $X_{p,\ell}$ for **each** $h$. Taking $h$ arbitrarily large shows that $(1-p^{n_j-1})B_{n_j}/n_j\to X_{p,\ell}$, since $n_j\to1$ in $\mathbb Z_p$. This gives the asserted valuation test. Finally $N-1=p^a d$ on the indicated test, and $d\equiv\ell-1\bmod(p-1)$. Its least positive value is $\ell-1$, which is not divisible by $p$. For $a=0$ take $N=\ell$. ∎

[Kellner, Proposition 6.2](https://arxiv.org/pdf/math/0409223#page=31), already identifies the special second-order irregular pair with $p^2\mid B_{1,\omega^{\ell-1}}$; his [paper on A092291, §5](https://arxiv.org/pdf/math/0410297#page=10) treats the corresponding prime-power candidates. The formula above gives the valuation at every $N$ and every order, without assuming nonsingularity of an irregular pair. The [Lean source](BacherLocalHeight.lean) verifies the finite diagonal test directly for the original divided numerator (any multiplicity), independently of the analytic argument. It uses the sources in the [earlier replay archive](bacher-exact-range-lean.tar.gz): unpack the archive beside this module and append `BacherLocalHeight` after `BacherExactOriginal` in the replay script's module list. `OMA.BacherLocalHeight.first` uses just `propext`, `Classical.choice`, and `Quot.sound`.

## Class numbers and small character orders

Let $h_p^-=h(\mathbb Q(\zeta_p))/h(\mathbb Q(\zeta_p)^+)$ and let $i(p)$ count the irregular indices at $p$. The relative class-number formula is $h_p^-=2p\prod_{\chi\ {\rm odd}}(-B_{1,\chi}/2)$. The only omitted odd character in our branch list is $\omega^{-1}$; the character sum $pB_{1,\omega^{-1}}$ is $-1\bmod p$, so $v_p(B_{1,\omega^{-1}})=-1$. Consequently

$$\boxed{\sum_{\ell=2,4,\dots,p-3}\delta_{p,\ell}=v_p(h_p^-).}$$

Exactly $i(p)$ summands are positive, by ordinary Kummer congruences (or the mod-$p$ comparison in [Theorem 5.2(c)](https://sites.lsa.umich.edu/kartikp/wp-content/uploads/sites/1326/2024/07/L5.pdf)). Thus $p^2$ divides some $Q(N)$ **if and only if** $v_p(h_p^-)>i(p)$. In particular, universal squarefreeness of this quotient is equivalent to the minimal-valuation equality at every prime. Whether that holds everywhere remains open.

There is also an elementary bound within each character order. Set $b=(p-1)/\gcd(p-1,\ell-1)$. If $b<p-1$, then

$$\sum_{\operatorname{ord}(\omega^{\ell-1})=b}\delta_{p,\ell}\le\varphi(b)-1.$$

Indeed, the $\varphi(b)$ odd characters of order $b$ are the Galois orbit of any one of these characters. Every conjugate of $B_{1,\chi}$ is integral away from $p$ by its finite sum, and is also $p$-integral: none is $\omega^{-1}$. Their product is a nonzero rational integer. Pairing $u$ and $p-u$ gives $|B_{1,\chi}|\le(p-1)^2/(4p)<p$ in every complex embedding. Thus the absolute norm is strictly below $p^{\varphi(b)}$, giving the inequality. For the full order $b=p-1$, multiply the norm by $p$ to absorb the exceptional denominator; the corresponding bound on the sum of the nonexceptional heights is $\varphi(b)$. In particular no proper quadratic-order branch contributes, and **proper orders four and six have total height at most one**: at most one character in each conjugate pair contributes, and no such character can supply a square.

## A squarefree interval and a density

[Hart, Harvey and Ong](https://arxiv.org/pdf/1605.02398) verified the Vandiver and Iwasawa conditions for every prime $p<2^{31}$, in particular $v_p(h_p^-)=i(p)$ throughout that range. Their computation therefore excludes every such $p^2$ at every input. To bound $N$ itself, Theorem 1 requires $N\ge1+(\ell-1)p^2$ and $p\mid\operatorname{num}(B_\ell)$. For $\ell\le206$ the [Luschny–Wagstaff factor data in A326727](https://oeis.org/A326727/b326727.txt) give the least value of that expression with $p>2^{31}$ as $2\,216\,059\,874\,348\,209\,948\,858$, from $(\ell,p)=(58,6\,235\,242\,049)$. For $\ell\ge208$ the next prime after $2^{31}$, namely $2\,147\,483\,659$, gives $N\ge1+207(2\,147\,483\,659)^2=954\,619\,015\,594\,109\,854\,168$. This proves the interval stated above. The endpoint is a bound, not a known failure of squarefreeness.

Over **all even inputs** the natural density of squarefree $Q(N)$ exists and is at least $1-2^{-31}$. In fact truncating to $p\le Y$ gives a finite union of periodic congruence conditions by Theorem 1. The omitted bad inputs are among $p^2\mid N-1$ for $p>Y$. Up to $X$, at most $X/(2p^2)+1$ even inputs lie in each such class for an odd $p$, and only $p<\sqrt X+1$ need be counted. The upper relative density of the tail is therefore at most $\sum_{p>Y}1/p^2\le1/Y$ for integer $Y$. This proves convergence of the truncated densities, and the numerical bound follows from the absence of small squares. If a square ever occurs, one entire arithmetic progression carries it, so that the density is strictly less than one.

The [verification script](bacher_local_heights.py) recomputes the Bernoulli numerators, proves primality of each listed factor, and checks every product through $B_{206}$. It also compares 692 original local values and 134 exact algebraic norms with the character-sum calculation. Run:

~~~sh
curl -fLo b326727.txt https://oeis.org/A326727/b326727.txt
uv run --with python-flint python bacher_local_heights.py b326727.txt
~~~
