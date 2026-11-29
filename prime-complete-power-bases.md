# Prime-complete windows containing a power: variable bases and an exact small-base classification

Let $P$ be the largest prime factor of $N=m(m+1)\cdots(m+k-1)$, with $m\ge1$ and $k\ge2$. Following Ken Clements, the window is **prime-complete** when every prime up to $P$ divides $N$. The proposed largest starts are $440$ for [triples, A398139](https://oeis.org/A398139) and $63$ for [quadruples, A398140](https://oeis.org/A398140). The following restrictions hold in every position of the window.

1. Given $k$ and $R$, there are effectively finitely many such windows containing a power $b^a$ with $b\ge2$ and $\Omega(b)\le R$. Here $\Omega$ counts prime factors **with multiplicity**. The base, its primes, and the exponent may all vary. In particular this proves effective finiteness for the entire class containing any prime power, and for bases that are products of any fixed number of variable primes.
2. For $2\le b\le1000$, with no exponent bound, the exact triple starts containing any $b^a$ are $1,2,3,4,5,8,14,20,48,54,98,350,440$. The quadruple starts are $1,2,3,4,5,7,63$. We allow $a=0$. Consequently any new triple or quadruple must avoid **every power of every integer from $2$ through $1000$**. The bound in the first result is far too large to turn the arbitrary-base prime-power case into this exact classification.

## Uniformity in the prime factors of the base

Write $z=b^a$, $L=\log a$, and $R\ge\Omega(b)$. Every prime factor of $b$ is at most $P$ when $a>0$, so $b\le P^R$. For $k\le z$, each window member is at most $2z\le z^2$, and prime completeness gives

$$\vartheta(P)=\log(P\#)\le\log N\le2ka\log b\le2kaR\log P.$$

At least one of $z-1,z+1$ belongs to the window. These contain respectively $\Phi_a(b)$ and $\Phi_{2a}(b)$. [Bilu, Gun and Hong, §9, (9.1)](https://arxiv.org/pdf/2108.09857) show, uniformly in the integer $b\ge2$, that $\Phi_d(b)$ has a prime factor at least $d\exp(\log d/(2000\log\log d))$ for $d\ge\exp(10^6)$. The bound is increasing here. The uniformity is necessary: the classical fixed-base result alone cannot exclude a sequence of different prime bases.

Here are explicit, deliberately loose ceilings. If $L\ge3^{16}$, put $t=\log L\ge16$. Then $e^{t/2}=e^8 e^{t/2-8}\ge1024(1+t/2-8)\ge64t$. Thus $L\ge4000(\log L)^2$, giving $P\ge aL^2$. The elementary Chebyshev estimate $\vartheta(P)\ge P/2$ holds for $P\ge100^4$ (also proved in the accompanying Lean source). Hence $P\le4kaR\log P$. Since $x/\log x$ increases for $x>e$, and $\log(aL^2)=L+2\log L\le2L$, these estimates give

$$aL/2\le P/\log P\le4kaR,\qquad L\le8kR.$$

If $z<k$ then $a\le z<k$ already. In all cases $a\le A=4^{3^{16}+8kR+1}$. This also gives an effective height for arbitrary fixed $k$: $\Omega(z)\le AR$, and, when $z\ge k$ and $P\ge100^4$, the displayed upper bound and $\log P\le2\sqrt P$ give $P\le(8kAR)^2$. Thus

$$m\le \max\!\big(k,\,\max(100^4,(8kAR)^2)^{AR}\big).$$

For the original triple and quadruple statements, [PrimeCompletePowerBudget.lean](PrimeCompletePowerBudget.lean) instead reuses the computable primorial bound from [PrimeCompleteFactorBudget.lean](PrimeCompleteFactorBudget.lean) to bound the start. The only published input left as an explicit hypothesis of its theorems `exponent_le`, `triple` and `quadruple` is the displayed consequence of Bilu–Gun–Hong. This is a conventional proof using that theorem, rather than a formalization of their transcendence estimate.

## Exact classification through base 1000

If $b=c^t$ with $t>1$ then $b^a=c^{ta}$, so it suffices to treat the 959 bases from 2 to 1000 that are not themselves perfect powers. For $a>6$, Bang–Zsigmondy's primitive divisor theorem gives $P\ge a+1$. Indeed, if the minus neighbor is present take a prime of order $a$ modulo which $b^a=1$; otherwise take a prime of order $2a$ from the plus neighbor. See [Glasby–Lübeck–Niemeyer–Praeger, Lemma 2.1](https://doi.org/10.1017/S1446788715000269) for the theorem and its exceptions. Write $J=\{-3,-2,-1,1,2,3\}$. Every prime $q\le a+1$ not dividing $b$ must satisfy $b^a\equiv j\pmod q$ for some $j\in J$. Using all six shifts at every position only enlarges this necessary condition.

Run `python3 check_prime_complete_power_bases.py` in the directory containing [the verifier](check_prime_complete_power_bases.py). It checks:

* $0\le a<300$: a small prime can exclude a power when $a>6$; for the rest, form each positive window product and remove successive primes until the first missing prime. The remaining cofactor is 1 exactly in the prime-complete case.
* $300\le a\le8\cdot10^9$: intersect the discrete-log conditions for primes $q\le300$ with $q\nmid b$. The period is the lcm of the orders seen. Discard representatives larger than the interval maximum; all subsequent lifts are larger still. No exponent survives in the interval for any base; the largest probe needed is 149 (base 953).
* $a>8\cdot10^9$: set $D=2048$. For each probe define $h=(q-1)/\gcd(D,q-1)$. Since $b^{Dh}\equiv1\pmod q$, the necessary test $b^{ah}\in\{j^h:j\in J\}\pmod q$ only depends on $a\bmod D$. Intersect these 2048-residue tests across primes. The largest probe required is 18433 (base 722), much smaller than $P$. For each base $b\ge5$ the resulting classes force $a\equiv0\pmod{256}$. For $b=3$ they force $a\equiv0$ or $1\pmod{256}$; for $b=2$, the same two classes modulo 128 suffice.

To exclude the remaining classes, apply [Bennett–Martin–O'Bryant–Rechnitzer, Theorem 1.2](https://arxiv.org/pdf/1802.00085). For both $d=24,48$, every reduced residue $j$, and $x\ge8\cdot10^9$, it gives $\vartheta(x;d,j)>x/\varphi(d)-x/(160\log x)$. In particular the lower bounds $19x/160$ for modulus 24 and $9x/160$ for modulus 48 suffice.

* **Anchor 0.** For $q\equiv5\pmod{24}$, both 2 and 3 are quadratic nonresidues and $-1$ is a square. If $q\le a$ and $q\nmid b$, $b^a$ is a square, so among $J$ it can only be $\pm1$. In fact it has odd order because $4\mid a$ and $v_2(q-1)=2$. This forces $+1$. The order of $b$ divides both $a$ and $q-1$, hence divides $a/64$ if $256\mid a$, and divides $a/32$ if $128\mid a$. Write $s=64$ except that $s=32$ for $b=2$. All these primes divide $b(b^{a/s}-1)$, **including the omitted prime divisors of $b$**. Therefore $19a/160<\vartheta(a;24,5)\le(1+a/s)\log b$. But $\log b<7$ if $s=64$, or $\log b<1$ if $s=32$; either contradicts this inequality.
* **Anchor 1, $b=2$.** Use $q\equiv13\pmod{24}$. Here 2 is a nonsquare, 3 and $-1$ are squares, and $v_2(q-1)=2$. Since $a$ is odd, the only available residues of $2^a$ are $\pm2$. The factor $2^{a-1}$ has odd order, so the sign is positive. Every such $q\le a$ then divides $2^{(a-1)/32}-1$, contradicting the same modulus-24 lower bound.
* **Anchor 1, $b=3$.** For $q\equiv41\pmod{48}$, 3 is a nonsquare, 2 and $-1$ are squares, and $v_2(q-1)=3$. The same argument forces $3^a\equiv3\pmod q$ and $q\mid3^{(a-1)/32}-1$. Now $\vartheta(a;48,41)>9a/160$, while $((a-1)/32)\log3<9a/160$.

This proves the second result. It does not require a table of smooth solutions of Pell equations. Størmer's theorem fixes the set of allowed primes in the *whole* window; the small-base classification restricts just one entry. The two named OEIS maxima without a restriction on any entry remain unresolved by these arguments.
