# An exact scan of the far prime region in 17 exponent-of-seven rows

Let $W(n)=\sum_{d\mid n}d\tau(d)$. A solution of the A245212 balance
$W(n)+\sigma(n)=2n\tau(n)$ cannot have

$$n=2^6\,7^a p^b q^c,\quad 110\le a\le126,\quad 7<p<q,\quad b,c\ge1,$$

with primes $p,q$ and $p>3H/D$, where for $h=2^6 7^a$ we write
$H=2h\tau(h)$, $D=H-W(h)>0$. This is a computational certificate for the
far part of each row. The smaller middle primes still need the near-pole
proofs; the scan does not exclude those or settle the full conjecture.

## Why the finite search is exhaustive in this region

Put $S=\sigma(h)$ and $C=(b+1)(c+1)$. The divisor-count bound gives

$$S<DC,\qquad p(DC-S)\le2HC.$$

These inequalities follow from the prime-power moment expansion and have
been checked at the original equality in Lean (`RankThreeFiveCount245212.lengths`
and `CountWindowTail245212.sound`; see the
[checked count-window development](rank-three-seven-exclude-through109-245212.md)).
When $p>3H/D$ they imply

$$C\le\left\lfloor\frac{pS}{pD-2H}\right\rfloor.$$

Moreover $C$ is composite. Let $C_0$ be the first composite integer at least
$\max(4,\lfloor S/D\rfloor+1)$. Since $C/(DC-S)$ decreases for $C>S/D$,

$$\left\lfloor\frac{3H}{D}\right\rfloor+1\le p\le
\left\lfloor\frac{2HC_0}{DC_0-S}\right\rfloor.$$

This bound does not use a residue restriction. For every prime in the window
the scanner iterates the product interval by $x=b+1$ and the resulting
integer interval of $y=c+1$. With $m=h p^b$, write $U=W(m)$,
$V=\sigma(m)$ and $M=2m\tau(m)$. The leading base-$q$ digit bound makes

$$E=(M-U)y-V>0,\qquad q=\left\lceil\frac{U(y-1)+V}{E}\right\rceil.$$

This is the previously checked `Large245212.force` recovery used by
`RankThreeFiveCount245212.reject_lengths`. Any solution must also satisfy
$q\mid U+V$, by reducing the balance modulo $q$. For the small number of
surviving candidates the scanner checks the original equality, even if
they are composite. No primality test for this last candidate is necessary
to certify zero hits.

The only operations needed are integer division, multiplication and powers;
the implementation uses GMP with no extraction of floating-point bounds.
The middle primes are enumerated by Eratosthenes, and a two-worker replay
requires no prior Lean objects. Each prefix moment uses

$$\sigma(r^e)=\frac{r^{e+1}-1}{r-1},\quad T=(e+1)r^e,\quad
W(r^e)=\frac{rT-\sigma(r^e)}{r-1}.$$

The [Python replay](seven_far_replay_245212.py) computes the outside bounds
by summing individual prime-power moments, independently of these formulas.
An independent direct Python enumeration agreed with the three sample prime
windows (120 consecutive integers each) at 400,000, 2,000,000 and 10,000,000
in the hardest row, $a=126$.

| $a$ | First tested integer | Last tested integer | Primes | Length pairs | Divisor candidates |
|---:|---:|---:|---:|---:|---:|
| 110 | 14898 | 131996 | 10581 | 38622 | 0 |
| 111 | 15962 | 589824 | 46481 | 118131 | 0 |
| 112 | 17167 | 164432 | 13078 | 40882 | 0 |
| 113 | 18541 | 3151872 | 224842 | 268778 | 0 |
| 114 | 20124 | 378514 | 29902 | 99346 | 0 |
| 115 | 21967 | 112532 | 8203 | 65761 | 0 |
| 116 | 24141 | 308077 | 23961 | 148514 | 0 |
| 117 | 26742 | 165487 | 12196 | 95597 | 0 |
| 118 | 29911 | 1919232 | 140127 | 424985 | 0 |
| 119 | 33855 | 804305 | 60639 | 327580 | 1 |
| 120 | 38901 | 1672704 | 122128 | 709629 | 0 |
| 121 | 45582 | 1574092 | 114631 | 579293 | 0 |
| 122 | 54851 | 2179938 | 155737 | 726047 | 3 |
| 123 | 68568 | 962344 | 68977 | 1065224 | 0 |
| 124 | 90948 | 1344000 | 94349 | 2023742 | 2 |
| 125 | 133987 | 3870720 | 262172 | 6554105 | 8 |
| 126 | 250807 | 16093440 | 1014629 | 26620139 | 10 |

All equality counts were zero. The last row took about nine seconds on two
cores of an Apple Silicon Mac Studio while other Lean workers were active.
To replay, install GMP and compile the [scanner](seven_far_245212.cpp).
For Homebrew on Apple Silicon:

```sh
c++ -O3 -std=c++17 -isystem /opt/homebrew/include -L/opt/homebrew/lib \
    seven_far_245212.cpp -lgmpxx -lgmp -o seven-far
python3 seven_far_replay_245212.py ./seven-far
```
