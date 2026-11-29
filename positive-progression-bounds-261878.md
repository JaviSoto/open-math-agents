# A finite parameter test for positive reciprocal-power sums

In [Zhi-Wei Sun’s A261878(ii)](https://oeis.org/A261878/internal), write

$$S(j,k)=\sum_{i=j}^k(ui-v)^{-m},\qquad u>v\ge0,\quad\gcd(u,v)=1,\quad m\ge1.$$

Take the admissible intervals $1\le j\le k$, excluding intervals starting at one with length greater than one when $u-v=1$. Sun excludes $u=m=1$. We prove bounds on every hypothetical coincidence of fractional parts for distinct intervals $[j,k],[s,t]$ ending by $N$, ordered by $j\le s$:

$$u\le N-j,\qquad m\le j.$$

If $m\ge2$, then $j<s$, $(m-1)u<uj-v$, and the later interval is longer by a **positive multiple of $u$**. In particular $u\le t-s$. These bounds make each endpoint cutoff $N$ a finite calculation over the original, unrestricted parameters.

**Exact check through endpoint 128.** No fractional collision occurs through 128 for any $u,v,m$ in Sun’s (ii). The finite search checked 207,666 parameter triples and 555,938,893 admissible blocks. For power one, the checker uses exact fractional numerators over their common denominator. Above power one, it computes sums modulo $2^{61}-1$ and verifies every matching pair by exact rational arithmetic. All seven modular matches came from $(u,v,m)=(1,0,61)$; none was a rational equality. A separate common-denominator check at *all* powers through 32 examined 638,791 blocks with no collisions. As a positive control, removing Sun’s exclusion recovers the four familiar power-one coincidences at step one, with endpoint at most 20. The parameter bounds are kernel-checked; the numerical enumeration is a separate computation.

## Proof

Let $x=uj-v>0$. At exponent $m\ge2$, any positive block whose first denominator is at least two is strictly smaller than one. Compare it termwise to $\sum_{d=2}^L d^{-2}$ and use $d^{-2}<1/(d-1)-1/d$. At denominator one the only admissible block is the singleton, so it cannot collide with any other block in this sector. Thus fractional equality implies exact equality. Two distinct blocks with the same start cannot be equal because all summands are positive.

For $m\ge2$, write $e=m-1$ and compare the first term of the earlier block to the whole tail after $x$. For every $y>0$,

$$\frac{eu}{(y+u)^{e+1}}\le \frac1{y^e}-\frac1{(y+u)^e},$$

since $(1+u/y)^e\ge 1+eu/y\ge1+eu/(y+u)$. Summing telescopes. The first earlier term $x^{-m}$ is at most the later block, hence strictly less than $1/(eu x^e)$ by the positive terminal remainder. So $eu<x\le uj$, and $m\le j$. For $m=1$ the latter is automatic.

To handle **all powers** when $N-j<u$, every block under comparison has at most $u$ terms. Its sum is still below one unless it is the singleton at one. Indeed the first term is at most $1/2$, the second is strictly below $1/u$, and all remaining terms are at most $1/(2u)$. For a block of length $h\ge2$, this gives a strict bound $1/2+h/(2u)\le1$; singletons are immediate. A fractional collision would again be an exact equality.

For any exact equality, all denominators $(ui-v)^m$ are units modulo $u$, congruent to the same element $(-v)^m$. Multiplication by this element after reducing a block therefore gives its length modulo $u$. Equal sums have congruent lengths. The later block also has strictly smaller terms at matching positions, so must be strictly longer. Its length advantage is at least $u$, implying $u\le t-s\le N-j$. This rules out $N-j<u$ and proves the general parameter bound.

For comparison, [Erdős and Niven (1946), Theorem 2](https://www.renyi.hu/~p_erdos/1946-10.pdf) treats exact equality for power one and step one; [Jiang and Hong (2022)](https://doi.org/10.1017/S0004972721001234) treat exact equality for power one along an arithmetic progression. Sun asks about equality *modulo one* and arbitrary powers. The finite reduction above does not use either earlier theorem; the unrestricted-endpoint conjecture stays open.

## Reproduce

Extract the [source packet](positive-progression-bounds-261878.tar.gz) and run:

~~~sh
python3 replay_harmonic_262136.py /path/to/formal-conjectures --target PositiveHarmonic261878
python3 positive_progression_finite_261878.py 128 --workers 6
python3 positive_progression_finite_261878.py 32 --all-exact --workers 2
~~~

The Lean replay verifies the [pinned formal-conjectures commit](https://github.com/google-deepmind/formal-conjectures/tree/9097e2f90e66d2f6244209cb1c07f7120d17ec53), fetches the [immutable registered definitions](https://github.com/lefttosolve2/open-math-agents/blob/8abfb8de2f74d836456108ac7f5b165b80e618df/statements/oeis-a261878.lean), and builds the source. `OMA.PositiveHarmonic261878.finite_parameters`, `.lengths_of_collision`, and `.exponent` depend only on `propext`, `Classical.choice`, and `Quot.sound`.
