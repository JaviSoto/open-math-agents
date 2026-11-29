# How large a denominator must a reciprocal-power collision reach?

Let $u>v\ge0$ with $u$ odd, and take an integer $m\ge2$. In [part (ii) of Zhi-Wei Sun’s A262136 conjecture](https://oeis.org/A262136/internal), the denominators on an interval $[j,k]$ are $ui-v$. Its sum is

$$T_r(j,k)=\sum_{i=j}^k\frac{(-1)^{i-rj}}{(ui-v)^m},\qquad r\in\{0,1\}.$$

Use Sun’s admissible intervals: $1\le j\le k$, with $j>1$ whenever $u-v=1$ and $k>1$. If two different intervals have the same fractional part, write $D=u\max(k,t)-v$ for the largest denominator on them. We prove:

1. **Height.** $D>2^{m-\nu_2(m)}$, where $\nu_2(m)$ is the exponent of 2 in $m$. For example, at power 11 there is no collision up to denominator 2048, including that endpoint. At power 12 the bound is 1024. No coprimality assumption is needed.
2. **Even exponents.** If $m$ is even and $j\le s$, a collision requires $j<s$ and $k<t$. In particular, nested intervals cannot collide. If signs restart at the left endpoint ($r=1$), the two starts must also have the same parity, even if the intervals are disjoint. There is no upper bound on the denominators in these exclusions.
3. **Opposite starts and overlapping intervals.** For $r=1$, starts of opposite parity and overlapping intervals cannot collide for *any* $m\ge2$.

These are restrictions on hypothetical collisions. They do not settle the unrestricted conjecture (ii).

## Proof

On an interval in an odd-step progression there is a unique denominator with largest 2-adic valuation. Indeed, if two have the same valuation $E$, their indices differ by a multiple of $2^E$; moving $2^E$ places from the first gives a strictly higher valuation, since its odd cofactor increases by $u$. Any interval with at least two terms contains an even denominator. Call this unique maximizer its *peak*.

Equal fractional parts would give an integer difference $z$ of the two sums. With reset signs and opposite start parity, the coefficients on a nonempty overlap are $\pm2$; elsewhere on the union they are $\pm1$. The unique peak at valuation $E\ge1$ then contributes 2-adic norm at least $2^{mE-1}$. All other terms have norm at most $2^{m(E-1)}$, and $|z|_2\le1$. The ultrametric inequality rules this out.

Otherwise the intersection cancels, leaving one or two disjoint intervals with coefficients $\pm1$. A single positive-valuation peak again precludes an integer sum. Two singleton intervals with odd denominators at least two cannot contribute an integer: their terms have different magnitudes and the sum of the magnitudes is less than one. A single singleton is immediate. If a block begins at denominator one, admissibility makes it the singleton $[1,1]$; its sum is an integer, whereas any block beginning later has magnitude strictly between zero and one by alternating monotonicity.

Thus there are two tied peaks $2^Ea,2^Eb$, with $E\ge1$ and distinct odd $a,b$. Write their signs as $w_1,w_2\in\{1,-1\}$. In the proposed integer equality, multiply by $(2^Eab)^m$. The integer and all nonpeak contributions then have 2-adic valuation at least $m$. The peak contributions give

$$2^m\mid w_1 b^m+w_2a^m.$$

Both $a^m-b^m$ and $a^m+b^m$ are even; one is divisible by $2^m$. Hence $2^{m+1}\mid a^{2m}-b^{2m}$. Lifting the exponent gives

$$\nu_2(a^{2m}-b^{2m})=\nu_2(a-b)+\nu_2(a+b)+\nu_2(m)$$

(take $a>b$ in this expression). Of $a-b$ and $a+b$, one is exactly twice an odd integer. The other is consequently divisible by $2^{m-\nu_2(m)}$, so $a+b\ge2^{m-\nu_2(m)}$. Finally $a+b<2\max(a,b)\le2^E\max(a,b)\le D$.

For even $m$, the congruence modulo four forces $w_1\ne w_2$: the even powers of both odd cofactors are one modulo four. Both peak denominators are even, so their indices have the same parity. If one interval lies inside the other and the overlap cancels, the two remaining peaks carry signs from the same outer block and thus the same weight. If the blocks are disjoint and reset their signs at starts of opposite parity, the sign of the second block is subtracted in the difference, making the peak weights equal again. This proves the shape restriction.

## Lean and replay

The proofs use the [original problem definitions](https://github.com/lefttosolve2/open-math-agents/blob/47761fe9e7c90dd9a08f263acf328fd03675c025/statements/oeis-a262136.lean) and mathlib’s two-adic norm and lifting-the-exponent identity. The root theorems are `OMA.AlternatingHeight262136.counterexample_height` and `.even_shape`. The overlap case is `OMA.AlternatingPeak262136.original`; the signed peak congruence is `OMA.AlternatingUnitGap262136.peak_congruence`.

Extract the [Lean source packet](alternating-progression-two-adic-262136.tar.gz). With [formal-conjectures at the pinned commit](https://github.com/google-deepmind/formal-conjectures/tree/9097e2f90e66d2f6244209cb1c07f7120d17ec53) and its dependencies installed, run:

~~~sh
python3 replay_harmonic_262136.py /path/to/formal-conjectures --target AlternatingHeight262136
~~~

The script verifies the downloaded statement’s checksum and builds each proof module in a temporary directory. The root proofs depend on `propext`, `Classical.choice`, and `Quot.sound`.
