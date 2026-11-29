# Almost all harmonic segments have distinct fractional parts

Let $H(a,b)=\sum_{a\le j\le b}1/j$. Let $A(N)$ count the different fractional parts of these sums for $1\le a\le b\le N$, as in [Sun's A261878](https://oeis.org/A261878) and its [registered statement](https://lefttosolve.com/p/oeis-a261878). We obtain

$$
0\le 1+\frac{N(N-1)}2-A(N)
\le \exp\!\left((\log2+o(1))
                 \frac{\log N}{\log\log N}\right).
\tag{1}
$$

The comparison count discards $[1,b]$ for $b\ge2$, whose sums differ from $H(2,b)$ by $1$. Exactly $1+N(N-1)/2$ intervals remain. Sun conjectures that their deficit is **four** for every $N>20$; (1) does not bound it by a constant. In particular (1) does not decide Erdős and Niven's original question of whether infinitely many nontrivial congruences occur.

The estimates below for signed denominators and the sizes of the two surviving blocks also apply to [Sun's alternating A262136](https://oeis.org/A262136). The inference about *how many* collisions occur uses uniqueness of positive harmonic segment sums; we do not make that inference for the alternating sequence.

## A denominator estimate for either sign

Let $I=(a,a+h]\cap\mathbb Z$ with $a\ge0$, $D$ the denominator in lowest terms of $\sum_{i\in I}\epsilon_i/i$, where all $\epsilon_i=\pm1$, $M=\mathrm{lcm}_{i\in I}i$, and $L_j=\mathrm{lcm}(1,\ldots,j)$, with $L_0=1$. Then

$$
D\mid M,\qquad M\mid\operatorname{lcm}(D,L_{h-1}),\qquad
\binom{a+h}h\mid M,\qquad M\mid\binom{a+h}h L_h.\tag{2}
$$

For the second assertion, a prime power in an individual denominator which fails to divide $D$ must occur in another denominator: isolate the term by subtracting the sum of the rest, and take the LCM of their denominators. This prime power then divides a nonzero difference of size at most $h-1$. For the last two assertions use Kummer's carry formula. A carry at position $i$ when adding $a$ and $h$ in base $p$ means $a\bmod p^i+h\bmod p^i\ge p^i$, so some multiple of $p^i$ lies in the block. Conversely, if $p^i>h$ and it divides a block member then a carry occurs. The smaller positions are covered by $L_h$. [HarmonicBlockDen.lean](HarmonicBlockDen.lean) proves (2) and the resulting numerical sandwich on the pinned Mathlib. Since $\log L_h=O(h)$, we have uniformly in the signs

$$\log D=\log\binom{a+h}h+O(h).\tag{3}$$

## Where a collision can survive

Take two distinct canonical intervals with equal fractional parts. The isolated interval $[1,1]$ does not collide with another: a nontrivial consecutive block contains a unique term with the largest power of two in its denominator, so its sum is nonintegral. (An odd singleton $j>1$ is immediate.) The same argument applies with arbitrary **fixed signs attached to the indices**. Cancel common indices in the two original intervals. A single surviving block cannot have integral sum. Otherwise write the two surviving blocks as $[a,b]$, $[c,t]$, with $b<c$ and lengths $u,v$. The difference is a sum of signed reciprocals on their union. Take $t$ as the local height, even when the original pair has a larger ambient bound $N$.

Here is the local obstruction. A prime $p$ occurring in only one of the denominators cannot cancel: multiply by the highest $p$-power and reduce modulo $p$. If it occurs in exactly two denominators $ip,jp$ and $p^2>2t$, then $i,j<p/2$ are distinct, and the numerator of $\pm 1/i\pm 1/j$ cannot vanish modulo $p$. Thus a prime occurring in at most two and at least one of the denominators must satisfy $p\le\sqrt{2t}$, or there is no collision.

In fact

$$c>v,\qquad \max(u,v)\le 2\sqrt{2t}.\tag{4}$$

If $c\le v$, Bertrand's postulate puts a prime in $(t/2,t]$ within the right block; it is the only denominator divisible by itself. To prove the length bound, use the [Sylvester–Schur theorem as stated by Erdős and Niven, p. 249](https://www.renyi.hu/~p_erdos/1946-10.pdf): a block of length $w$ starting above $w$ has a prime factor greater than $w$.

* If $a>u$, both blocks start above their own length. Apply the theorem to the longer block; the prime occurs at most once in each.
* If $a\le u$ and $v<b/2$, Bertrand gives $b/2<p\le b$, in the left block and at most once in the right. Hence $b\le2\sqrt{2t}$ and both lengths are at most this bound. The exceptional endpoint $b=1$ is immediate.
* If $a\le u$ and $v\ge b/2$, apply Sylvester–Schur to the right block. Its prime exceeds $v$ and $b/2$, so occurs at most once in each block, and $u\le b\le2v$.

For ordinary positive sums, put $U=H(a,b)$ and $V=H(c,t)$. Here $0<V<1$, by $c>v$. The possibilities are $U+V\in\mathbb Z$ or $U-V\in\mathbb Z$. In the latter case $U=V$ is impossible by the **exact** uniqueness theorem of [Erdős and Niven, Theorem 2](https://www.renyi.hu/~p_erdos/1946-10.pdf). Thus $U\ge1-V$. From (4), $V\ll t^{-1/2}$. For all sufficiently large $b,t$ we must have $a\le b/2$: otherwise $U\le\log 2+O(1/b)$. It follows that $b\le2u\ll\sqrt t$. The two block sums have equal reduced denominators since $U\pm V$ is integral. Applying (3) to the right block and bounding the left denominator by $L_b$, we obtain

$$
v\log(t/v)\le\log\binom tv\le O(b+v),\qquad v\ll b/\log t.
\tag{5}
$$

Here $\binom tv\ge(t/v)^v$ and $v\ll\sqrt t$. In particular $v<b/2$ for large $t$.

## A reciprocal-square phase at every large prime

Every prime $b/2<p\le b$ occurs only at $p$ in the first block and must occur at exactly one multiple $mp$ in the second. The two denominators must have the same $p$-adic valuation (otherwise the one with greater valuation cannot cancel), hence $p\nmid m$. Reduction modulo $p$ then gives $m\equiv\pm1\pmod p$. For every one of these primes there is therefore an integer $j\ge1$ and a choice of sign with

$$t-v<jp^2\pm p\le t,\qquad \left\|\frac{t}{p^2}\right\|\ll\frac1b.\tag{6}$$

The absolute value bars with double strokes denote distance to the nearest integer. The prime number theorem gives $\gg b/\log b$ such primes. There are $O(t/b^2+1)$ choices for $j$. For fixed $j$ and fixed sign, successive integer arguments $p>b/2$ give values $jp^2\pm p$ spaced at least $b-1$ apart. By (5), each such $j$ and sign accounts for at most one prime. Hence

$$b\ll(t\log t)^{1/3}.\tag{7}$$

This already gives a power saving. To obtain (1), apply the classical $k$th derivative estimate in [Heath-Brown, formula (1), with implied constant independent of $k$](https://arxiv.org/pdf/1601.04493). In the notation $e(z)=e^{2\pi iz}$, on an interval of integer length $M$ it gives, for $\lambda\le |f^{(k)}|\le A\lambda$ with constant sign,

$$
\frac{1}{M}\left|\sum e(f(n))\right|
\ll A^{2^{2-k}}\lambda^{1/(2^k-2)}
 + M^{-2^{2-k}}\lambda^{-1/(2^k-2)} .
\tag{8}
$$

Suppose for some fixed $\eta>0$ that
$b\ge\exp((\log2+\eta)\log t/\log\log t)$ along an unbounded sequence of collisions. Write $\alpha=\log t/\log b-2$. By (7), $\alpha\ge1-o(1)$. Choose $k=\max(2,\lceil\alpha+1/2\rceil)$, so $1/2\le k-\alpha\le3/2$ for large $t$. Let $1\le r\le (\log b)^2$, $f(x)=rt/x^2$, $M=b-\lfloor b/2\rfloor$, and translate its domain $(\lfloor b/2\rfloor,b]$ to $(0,M]$. We may use $\lambda=r(k+1)!t/b^{k+2}$ and $A\le3^{k+2}$. Our lower bound on $b$ implies $k=O(\log\log t)$, so the factors $r(k+1)!$ are $b^{o(1)}$ uniformly. In particular $b^{-3/2}\le\lambda\le b^{-2/5}$. Since $2^{2-k}(2^k-2)\ge2$ for $k\ge2$, (8) shows that every such sum is

$$\ll b\exp(-c\log b/2^k)\tag{9}$$

for an absolute $c>0$. The factor $A^{2^{2-k}}$ stays bounded. Moreover $2^k\ll(\log t)^{\log2/(\log2+\eta)}$, so (9) is $o(b/(\log b)^3)$.

Set $J=\lfloor(\log b)^2\rfloor$. The nonnegative Fejér kernel $J^{-1}|\sum_{r=0}^{J-1}e(rx)|^2$ is $\gg J$ when $\|x\|\le C/b$ for any fixed $C$ and large $b$. Expand the square and use (9) to count all integers $b/2<n\le b$ with $\|t/n^2\|\le C/b$. Their number is $O(b/J)+o(b/\log b)=o(b/\log b)$. This contradicts (6). We have proved the stated upper bound for $b$ with any $\eta>0$.

## Counting lost values

For sufficiently large $b$, (7) and $V\ll1/\sqrt t$ imply $V=o(1/b)$. For fixed $b$, the successive possible $H(a,b)$ are separated by at least $1/b$ and lie between $0$ and $1+\log b$. Thus only $O(\log(2b))$ such starts $a$ are close enough to an integer. For each left block, $0<V<1$ and $U\pm V\in\mathbb Z$ give at most two possible values of $V$. By Erdős–Niven, each is represented by at most one right block. Lastly, each pair of disjoint surviving blocks specifies at most three unordered pairs of original intervals: the blocks themselves, the two crossing intervals enclosing the gap, or the hull and the gap. Empty or invalid intervals are discarded. Consequently the number of collisions is at most $O(B\log(2B))$ when all possible $b\le B$. Each lost value beyond the first copy accounts for at least one colliding pair. This proves (1).

The use of a distinguished large prime in the two blocks is adapted from Erdős and Niven's 1946 proof for exact equality. The signed block denominator inequalities are kernel-checked; the asymptotic uses the cited classical prime and exponential-sum results and is presented here as a mathematical proof, not a complete Lean formalization. No priority claim is made for the asymptotic estimate.
