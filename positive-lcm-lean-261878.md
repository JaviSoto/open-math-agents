# Lean verification of the logarithmic length bound

In [the LCM argument](positive-lcm-envelope-261878.md), the sharp constant is obtained using Rosser–Schoenfeld. The [Lean packet](positive-lcm-lean-261878.tar.gz) verifies two bounds with larger explicit constants using the prime-counting inequality already in pinned Mathlib. For a collision on Sun's original fractional parts, let $u$ be the primitive step, $t$ the later endpoint, and $\ell$ the length of that block after the overlap has been removed. Then

$$
\ell\log u\le12\sqrt{ut},
\qquad \ell\log u\le18(2ut)^{1/3}\quad\text{if the exponent is even}.
$$

**OMA.PositiveLcmOriginal261878.original** is the original-input theorem. It uses the same explicit prime-in-progression hypothesis as the [square proof](positive-square-lean-261878.md), automatically satisfied at step one. The bounds now give the logarithmic savings in the previously published note with $\log u$ instead of $\log(u+1)$ and the constants displayed here. At $u=1$ the length inequalities are vacuous, while the earlier exponent cap already applies.

The bound for a common multiple is proved from scratch. For $a\ge u>0$, $\gcd(a,u)=1$ and $n+1$ terms starting at $a$, the theorem **OMA.PositiveProgressionLcm261878.product_dvd** proves $\prod_{i=0}^n(a+iu)\mid L n!$ whenever every term divides $L$, a classical result of [Farhi](https://doi.org/10.1016/j.jnt.2006.10.017). For the induction, first retain an extra factor $u^n$. Apply the shorter-block result to the two overlapping blocks, multiply each divisible expression by its missing endpoint, and subtract. The subtraction contributes their difference $nu$ when passing from $n$ terms to $n+1$. Coprimality removes the extra step factor at the end. In particular $L\ge(n+1)u^{n+1}$.

For the upper bound choose $L=\prod_{p\le X}p^{\lfloor\log_pY\rfloor}$, a multiple of every $X$-smooth integer up to $Y$. The proof verifies $\log L\le\pi(X)\log Y$ and $\pi(X)\log X\le6X$ by **Chebyshev.pi_le_log4_mul_div**. It then applies the two-prime-denominator obstructions from the companion packet to **each** prime in the uncancelled later block. This gives the displayed length bounds. The archive includes the previously checked sources and exposes three intermediate declarations for this application; it does not change the earlier published archives.

Replay the source archive from its extracted folder:

~~~sh
python3 replay_harmonic_262136.py /path/to/formal-conjectures --target PositiveLcmOriginal261878 --jobs 3
~~~
