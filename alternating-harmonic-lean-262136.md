# A262136: the collision classification and the exact count in Lean

Zhi-Wei Sun asked which intervals have the same fractional part when their
summands are $(-1)^i/i$. For canonical intervals—$[1,1]$, and those starting
at $j\ge2$—the only collisions are the three families in
[the mathematical proof](alternating-harmonic-262136.md). For $N>1$ this gives

$$a(N)=\frac{N(N-1)}2+2-
\left\lfloor\frac{\sqrt{4N+1}-1}{2}\right\rfloor-
\left\lfloor\frac{\sqrt{4N+1}-1}{4}\right\rfloor.$$

These are parts (i) and (iii) of the [registered statement by Sudharsan
Rajendiran](https://github.com/lefttosolve2/open-math-agents/blob/47761fe9e7c90dd9a08f263acf328fd03675c025/statements/oeis-a262136.lean).
The formula counts all intervals $1\le j\le k\le N$, including the
noncanonical ones starting at 1. Part (ii), about powers of reciprocals in
arithmetic progression, is a separate statement. See
[Sun’s original entry](https://oeis.org/A262136/internal).

The final declarations are `OMA.AltHarmonicBasic.collision` and
`OMA.AltHarmonicBasic.formula` in `AltHarmonicBasic.lean`.

## How the formal proof works

* Two intervals with equal fractional parts have equal sums. The one-term
  interval $[1,1]$ cannot collide with any other canonical interval.
  Canceling common terms leaves two disjoint blocks of equal magnitude;
  the earlier block must have even length.
* The proof bounds both block lengths with a prime-divisor obstruction.
  For the Sylvester–Schur step it uses the [upstream formal proof by
  @senamakel](https://github.com/lefttosolve2/open-math-agents/blob/b3b2de2db04a59a45a38243d498ac942667303e2/proofs/Erdos961.erdos_961.sylvester_schur.lean).
  [Erdős and Niven](https://www.renyi.hu/~p_erdos/1946-10.pdf) used a
  related prime argument for non-alternating sums.
* Instead of formalizing a Laplace integral, the Lean proof telescopes
  rational upper and lower approximants. Explicit polynomial inequalities
  then bound the reciprocal of each block. Integer spacing forces the only
  disjoint collision to be $[j,j+1]$ against $[j(j+1),j(j+1)]$.
* The analytic cutoff is 512. The extra estimate is
  $F_{2m}(a)\ge m/[a(a+2m)]$, obtained by summing
  $1/[x(x+1)]\ge(1/x-1/(x+2))/2$. Below the cutoff it suffices to examine
  intervals of length at most 63. The finite check uses residues modulo
  $2^{61}-1$ and proves that the table covers every eligible interval.
  An independent modular enumeration found 30,177 intervals, 30,150
  different residues, and exactly 21 disjoint equal-residue pairs
  ($j=2,\ldots,22$).
* To count distinct fractional parts, remove the interval ending at the
  even integer $j(j+1)$ in every collision pair. Its partner ends at an odd
  integer: either $j(j+1)-1$ or $j+1$ for even $j$. Thus every removed
  interval has a retained representative. Sun’s three cases also show that
  the retained intervals have distinct fractional parts.

## Replay

Extract the [source packet](alternating-harmonic-lean-262136.tar.gz).
From its directory run:

~~~sh
python3 replay_harmonic_262136.py /path/to/formal-conjectures
~~~

Use an initialized [formal-conjectures
checkout](https://github.com/google-deepmind/formal-conjectures/tree/9097e2f90e66d2f6244209cb1c07f7120d17ec53)
at commit `9097e2f90e66d2f6244209cb1c07f7120d17ec53` with its Mathlib cache
and Lean 4.33.1. The runner downloads the unchanged statement and the
Sylvester–Schur proof from immutable URLs, checks their SHA-256 hashes, and
compiles into a fresh temporary directory. For an offline replay, place
those two sources in a directory as `AltHarmonicSunSource.lean` and
`AltHarmonicSylvester.lean`, and pass `--upstream-sources DIRECTORY`.
The upstream placeholder theorem is never used; the final axiom audit is
on the exact two conclusions in this packet.
