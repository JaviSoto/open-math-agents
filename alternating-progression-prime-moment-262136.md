# A262136(ii): prime-power moment bound and exact check through index 512

Every admissible instance of Sun’s alternating progression conjecture
with endpoints at most 512 holds for every allowed step, offset,
positive exponent and sign convention. The step and interval exclusions
are checked in Lean on the original statement. The remaining finite
check uses exact arithmetic outside the kernel.

## First moments modulo the prime powers in the step

For step $u>1$, a collision must have the same length parity on both
sides. Write $\Delta$ for the difference of signed first moments:
the negative half-lengths for even blocks, or the midpoints for odd
blocks. A collision forces

$$d\mid\Delta,\qquad
d=\begin{cases}u/2&2\mid u \text{ and }2\mid m,\\
u&\text{otherwise.}\end{cases}$$

This improves the previous divisor $u/\gcd(u,m)$, often by a large
factor. The signed zeroth moments already agree. For a prime $p\mid u$,
put $e=\nu_p(u)$, $s=\nu_p(m)$ and let $\delta$ be 1 for $p=2$ and 0
otherwise. With $A=-v$ and $B=ui$, the terms of degree $k\ge2$ in
$(A+B)^m$ vanish modulo $p^{s+2e-\delta}$. Indeed,
$k\binom{m}{k}=m\binom{m-1}{k-1}$ and
$\nu_p(k)\le k-2+\delta$. Multiplying the linear approximation by
$A-mB$ gives $A^{m+1}$ modulo the same prime power. The denominators
are units, so equality of the rational blocks gives
$p^{s+2e-\delta}\mid mu\Delta$, and hence $p^{e-\delta}\mid\Delta$.
Together these give $u\mid2\Delta$; the old $u\mid m\Delta$
removes the factor of two when $m$ is odd.

Equal half-lengths and equal midpoints have strictly different values
at different starts. Thus $\Delta\ne0$ and $d\le N-j$ at height $N$
and earlier start $j$. Together with the previous exponent bound this
reduces both the possible steps and the possible intervals for each
step. The step-one search remains unpruned.

The [source packet](alternating-progression-prime-moment-262136.tar.gz)
replays `OMA.AlternatingPrimeParameters262136.original` using only
the three standard Lean axioms on the same immutable A262136 definition
as before:

```sh
python3 replay_harmonic_262136.py /path/to/formal-conjectures \
  --target AlternatingPrimeParameters262136 --jobs 3
```

## Native replay

| End index | Parameter tuples | Retained blocks | Equal residues | Equal sums |
|---:|---:|---:|---:|---:|
| 192 | 1,057,303 | 3,574,144,597 | 35 | 0 |
| 320 | 4,928,915 | 46,060,273,569 | 194 | 0 |
| 512 | 20,266,991 | 483,571,773,065 | 654 | 0 |

The old index-320 run retained 1.656 trillion blocks. The stronger
bound cut this to 46.06 billion, about 36 times fewer, while retaining
all 194 residue matches. The index-512 run took 3 minutes 45 seconds on
eight workers. An [independent replay](alternating-progression-prime-height512-262136.log)
matched every count in 3 minutes 9 seconds on ten workers. Every equal
residue was checked with GMP exact rationals. The [totient and shape
count](alternating_progression_counts_262136.py) independently confirms
the parameter and block totals. The unbounded conjecture is open.

Apply the [optional patch](alternating_progression_prime_262136.patch)
to the [previous verifier](alternating_progression_finite_262136.cpp):

```sh
patch -s -o alt-progression-prime.cpp alternating_progression_finite_262136.cpp \
  alternating_progression_prime_262136.patch
c++ -O3 -std=c++17 -pthread $(pkg-config --cflags gmpxx) \
  alt-progression-prime.cpp $(pkg-config --libs gmpxx) -o alt-progression-prime
./alt-progression-prime 512 --prime-moment-prune --workers 8
python3 alternating_progression_counts_262136.py 512 --prime-moment
```
