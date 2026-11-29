# Exact arithmetic excludes seven-exponents 110 through 126 in A245212

There is no solution of
$W(n)+\sigma(n)=2n\tau(n)$, with $W(n)=\sum_{d\mid n}d\tau(d)$, of the form

$$n=2^6,7^a p^bq^c,\qquad 110\le a\le126,\qquad 7<p<q,\qquad b,c\ge1,$$

where $p,q$ are primes. This combines existing analytic bounds, checked in
Lean at the original equation, with finite exact arithmetic. The native
search is a reproducible computational certificate. The entire rows
[110](rank-three-seven-exclude110-245212.md) and
[117](rank-three-seven-exclude117-245212.md) also have independent Lean
kernel certificates; the native run does not substitute for those.
Combined with the [previous original-input reduction](rank-three-seven-exclude-through109-245212.md),
this rules out **every solution with exactly three odd prime factors
and $7\mid n$**.

## Coverage of the three prime windows

For $h=2^6 7^a$, write $A=W(h)$, $S=\sigma(h)$, $H=2h\tau(h)$ and $D=H-A$.
Here $D>0$. `FixedLeastStart245212.fixed` forces $p>A/(2D)$. The
following windows cover the remaining middle primes:

1. **Before the pole, $p<H/D$.** `RankThreePowerCut245212.bounded` gives
   $$b+1\le \left\lfloor \frac{Ap-1}{(p-1)(Ap-H(p-1))}\right\rfloor.$$
   At each $b$ the last prime and exponent are checked by the exact terminal
   digit test described below. No preliminary upper bound on $q$ is assumed.
2. **Between the pole and the far region, $H/D<p\le3H/D$.** The
   [Python replay](seven_near_replay_245212.py) evaluates the inequalities of
   `CountWindowPoleSqueeze245212.Numeric` at each prime where the shorter
   count bounds do not already apply. These give a finite rectangle for
   $(b,c)$. For $pD>2H$, the additional count bound gives
   $(b+1)(c+1)\le\lfloor pS/(pD-2H)\rfloor$. The lower bound
   $S<D(b+1)(c+1)$ applies throughout. The replay aborts if any affine
   hypothesis fails. All 17 rows also check that $H/D$ is not a prime.
3. **Far region, $p>3H/D$.** The [far certificate](seven-far-245212.md)
   already covers every possible prime and exponent there, using the same
   count bounds. Its outer bound is independent of residue filtering.

The file reader for the middle window checks the entire ordered list of
primes against a separately enumerated sieve, rejecting missing, extra
or misordered records. At exponent 126 the three windows cover respectively
3,790, 13,939 and 1,014,629 primes, with zero equalities in each.

## Last-prime recovery and its exact acceleration

For $m=hp^b$ put $U=W(m)$, $V=\sigma(m)$ and $J=2m\tau(m)$.
If $G=J-U$ is not positive, there is no extension. Otherwise the denominator
of the leading base-$q$ digit is $G(c+1)-V>0$, and

$$q=\left\lceil\frac{Uc+V}{G(c+1)-V}\right\rceil.$$ 

`PairExtension245212.last_log_base` bounds $c$ by
$1+\lfloor\log_R(U+V)\rfloor$ for $R=\max(p+1,\lfloor U/(2G)\rfloor)$.
The program upper-bounds this logarithm using exact bit lengths:
if $B$ and $L$ are the bit lengths of $R$ and $U+V$, then
$\lfloor\log_R(U+V)\rfloor\le\lfloor (L-1)/(B-1)\rfloor$.

On a dyadic interval of $c$, the rounded linear fraction giving $q$ is
monotone, so its endpoint values cover the entire image. The scanner checks
whichever interval is shorter. If it iterates $q$, the exact signed reverse
digit theorem `RankThreeLast245212.length_eq` recovers $c+1$ as

$$\left\lfloor\frac{q((q-1)V-U)}{(q-1)(J(q-1)-qU)}\right\rfloor.$$

An actual solution has nonzero reverse denominator and $q\mid U+V$.
Each surviving candidate is checked against the original integer equation.

Large powers need not be divided in every forward step. Set $P=p^b$ and
multiply both the numerator and denominator by $(p-1)^2$. Each is affine
in $P$ by the closed prime-power moments. First try the ceiling of the
ratio of leading coefficients. Checking the two rounding inequalities
only needs the signs of two integers $uP+v$. If $|v|<P$, a nonzero $u$
determines the sign; if $u=0$, use the sign of $v$. Every remaining case
can be checked exactly. If the tentative ceiling fails, the program uses
full integer division. The same expansion modulo $q$ can cheaply reject
some large divisibility tests; survivors still undergo the original
divisibility check. No approximate comparison is used to remove a row.

For exponent 126, the first window checked 74,408 first exponents.
The affine implementation took 39.4 seconds in the high-window benchmark
on two cores of an Apple Silicon Mac Studio, compared with 5 minutes 46
seconds for full-precision terminal division and exact logarithms on the
same region. Both runs gave zero equalities. The final version keeps direct
division for the smaller powers, where the near-window measurement favored
it. Its full near-window replay took 66 seconds on three cores.

The accelerated ceiling agreed with direct division on 792 independent
comparisons including close rounding boundaries and powers with exponent
12,000. Twelve numeric near-pole records passed the actual Lean `Numeric`
predicate, including the first two primes past the pole in the largest row.
The final high, near and far replays each checked all 17 rows and exited
without finding an equality.

## Replay

Use GMP and a C++17 compiler. On an Apple Silicon Homebrew setup:

```sh
c++ -O3 -std=c++17 -isystem /opt/homebrew/include -L/opt/homebrew/lib \
    seven_far_245212.cpp -lgmpxx -lgmp -o seven-exact
for a in $(seq 110 126); do ./seven-exact --high "$a" 2 || exit; done
python3 seven_near_replay_245212.py ./seven-exact --workers 3
python3 seven_far_replay_245212.py ./seven-exact --workers 2
```

This addresses the remaining 17 fixed exponents in the $v_2(n)=6$, least
odd prime 7 case, which the earlier reduction showed to be exhaustive for
seven-divisible rank-three solutions. Other prime supports and ranks of
A245212 remain open.
