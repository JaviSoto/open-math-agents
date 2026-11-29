# Different length parities cannot collide on a nontrivial progression

Let $u>1$, $0\le v<u$, and $\gcd(u,v)=1$. For any positive integer
$m$ and either sign convention in [A262136(ii)](https://lefttosolve.com/api/problems/oeis-a262136),
two admissible alternating segments on $ui-v$ of **opposite length
parities** have different fractional parts. No index or power is bounded.
The singleton of value $1$ or $-1$ is included with the exact admissibility
rule. Same-parity segments and the step-one higher-power case remain open
here.

Reduce modulo any prime $p\mid u$. Every denominator $ui-v$ is the
same nonzero residue $-v$. The alternating numerator sum is zero for
even length and $1$ or $-1$ for odd length. Thus the two rational sums
have different residues modulo $p$. At any start of denominator at least
two, the absolute value of an alternating block is at most $1/2$ and is
strictly smaller for an even block. A difference with absolute value
less than one cannot be a nonzero integer. If either admissible block
starts at denominator one it is the singleton at index one; every other
block has absolute value in $(0,1)$.

[`AlternatingProgression262136.lean`](AlternatingProgression262136.lean)
checks `OMA.AlternatingProgression262136.progression_mixed` with the
original sum $\sum_{i=j}^k(-1)^{i-rj}/(ui-v)^m$, $r\le1$, and the
admissibility convention above. It audits to the three standard Lean
axioms at `9097e2f90e66d2f6244209cb1c07f7120d17ec53`. The reusable
`alt_pos`, `alt_le_first`, and `block_size` lemmas also apply to
other alternating sums.

An additional necessary condition follows by expanding one order
further, without a new analytic estimate. For normalized positive
segments of the same parity whose sums agree, let $M_1$ be the signed
sum of their indices. In the ring modulo $u^2$,

$$ (ui-v)^{-m}=(-v)^{-m}igl(1+m u i/v\bigr). $$

The constant terms cancel, so $u\mid m(M_{1,\mathrm{left}}-M_{1,\mathrm{right}})$.
For even lengths $2a,2b$ this says $u\mid m(a-b)$; for odd lengths it
says $u\mid m$ times the difference of the midpoints. These congruences
are a further restriction on the remaining cases. They are not part
of the Lean declaration above.
