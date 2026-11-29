# The first undefined term of OEIS A092291

[A092291](https://oeis.org/A092291) asks, for the $j$th irregular prime $p$, for the first positive integer $m$ such that

$$Q(2m)=p,\qquad Q(N)=\gcd\!\left(N-1,\left|\operatorname{num}\!\left(B_N/N\right)\right|\right).$$

**There is no such $m$ at $j=61\,391$.** The irregular prime in question is $p=2\,096\,569$. Every earlier irregular prime occurs as an exact quotient. The obstruction is a single implication,

$$2\,096\,569\mid Q(N)\quad\Longrightarrow\quad 37\mid Q(N).$$

[Kellner's counterexamples](https://arxiv.org/pdf/math/0410297#page=3) show that the proposed *formula* for the first occurrence can fail: another irregular prime divides the quotient at the predicted index. Here one prime divides the quotient at **every** possible index for $p$. The first 65 terms listed by OEIS are unaffected.

## Why 37 always occurs alongside 2,096,569

For even $N\ge2$ and an odd prime $q$, Kummer's first congruence and von Staudt–Clausen imply

$$q\mid Q(N)\quad\Longleftrightarrow\quad q\mid N-1\ \text{ and }\ (q,N\bmod(q-1))\text{ is an irregular pair}.$$

The prime $p=2\,096\,569$ has precisely one irregular index: $k=1\,205\,276$. If $p\mid Q(N)$, then $N\equiv k\bmod(p-1)$. But $37\cdot36\mid p-1$, $k\equiv1\bmod37$ and $k\equiv32\bmod36$. Consequently $37\mid N-1$ and $N\equiv32\bmod36$. Since $(37,32)$ is irregular, $37\mid Q(N)$. This rules out the exact value $p$ for all $N$.

The full two rows can be checked without an irregular-prime table. Over $\mathbb F_p$, invert the denominator of

$$x\coth x=\frac{\cosh x}{\sinh x/x}
 =\sum_{j\ge0}\frac{2^{2j}B_{2j}}{(2j)!}x^{2j}.$$

Truncate in the variable $x^2$ at degree $(p-3)/2$. All factorials in the inputs are invertible, and every coefficient with $1\le j\le(p-3)/2$ vanishes exactly when $(p,2j)$ is irregular. The [standalone FLINT check](bacher_missing_prime.py) tests all $1\,048\,283$ positive indices at $p$, verifies its quotient by multiplying back, and finds just $1\,205\,276$. The same program verifies that $37$ has just $32$ and, as a control, $157$ has $62,110$.

## Why this is the first missing term

For each smaller irregular prime $p$, the [witness generator](bacher_first_missing.py) chooses an irregular index $k$ and an integer $j\ge0$, and sets

$$c=k-1+j(p-1),\qquad N=1+pc.$$

It requires $p\nmid c$ and tests every prime $q\mid c$ against its complete list of irregular indices: $N\bmod(q-1)$ must not be on that list. These conditions give $p\parallel N-1$, $p\mid Q(N)$, and no other possible prime factor. Thus $Q(N)=p$; finding the *least* witness for each preceding prime is unnecessary.

There are **61,390** such preceding irregular primes. For 61,205 of them the choice $j=0$ already suffices; the other 185 are covered by $j=1$ or $2$. The full search was repeated with [Buhler–Harvey](https://people.reed.edu/~jpb/bernoulli/) and [Hart–Harvey–Ong](https://doi.org/10.1090/mcom/3211), checking the complete published files before accepting the counts. All auxiliary primes tested in this part are below ten million.

## Reproduce

~~~sh
uv run --no-project --with python-flint python bacher_missing_prime.py
python3 bacher_first_missing.py To163.gz
python3 bacher_first_missing.py twobillion.tar.bz2
~~~

The first command needs no data files. For the last two place [the checksum reader](missing_squareclasses.py) beside the generator and supply [To163.gz](https://people.reed.edu/~jpb/bernoulli/To163.gz) or [twobillion.tar.bz2](https://web.maths.unsw.edu.au/~davidharvey/research/twobillion.tar.bz2). The argument ruling out all $N$ is mathematical; the complete irregular row and preceding positive witnesses are exact finite computations.
