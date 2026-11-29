# A262136(ii): all progression parameters checked through index 128

For Sun’s admissible intervals ending at or before index 128, the
progression-and-powers conjecture holds for every allowed step $u$,
offset $v$, exponent $m$, and either sign convention. Lean proves the
unbounded parameter reductions. The finite verification uses exact
integer and rational arithmetic outside the Lean kernel. The statement
with no bound on the endpoints remains open.

## Why only finitely many parameters remain

Write $j$ for the earlier start and $N$ for the endpoint bound. The two
intervals cannot start at the same place: extending one of them adds a
nonzero alternating tail of absolute value less than one. For unequal
starts a collision forces

$$
\frac{u}{\gcd(u,m)}\le N-j,\qquad
u\le m(N-j),\qquad m=1\text{ or }m<j.
$$

The first bound comes from reducing the rational sums modulo $u^2$.
For even blocks the first signed moment is minus the half-length; for
odd blocks it is the midpoint. Equality gives a congruence of these
moments modulo $u/\gcd(u,m)$. Equal-length blocks and odd blocks at an
equal midpoint are strictly ordered, so the moment difference cannot
vanish. Its absolute value is at most $N-j$. Mixed parities were
[already excluded for $u>1$](alternating-progression-parity-262136.md).

For the exponent restriction, the earlier magnitude is at least the
difference of its first two positive terms, and the later magnitude is
at most its first term. Their equality implies
$(u(j+1)-v)^m\le2(uj-v)^m$. Strict Bernoulli gives
$mu<uj-v$ when $m\ge2$. The allowed singleton at denominator one is
handled separately. These arguments use the exact immutable problem
statement. See the separate [spacing and exponent proof](alternating-exponent-spacing-262136.md).

## Finite replay

The [verifier](alternating_progression_finite_262136.py) enumerates every
remaining coprime $(u,v)$ and power, comparing the positive block
magnitudes modulo $2^{61}-1$. All denominators are smaller than that
prime. Equal rational magnitudes must give equal residues; every equal
residue is then compared using exact fractions. A signed fractional-part
collision would require equality of these magnitudes. The verifier also
tests its convention against the known ordinary harmonic collision.

| End index | Parameter tuples | Blocks | Equal residues | Equal sums |
|---:|---:|---:|---:|---:|
| 64 | 412,067 | 348,009,100 | 0 | 0 |
| 128 | 6,694,861 | 22,278,951,284 | 3 | 0 |

[128 replay receipt](alternating-progression-height128-262136.log). The
128 run took 4 minutes 37 seconds with 18 workers on the Mac Studio.
At 64 the sharper $N-j$ bound reduced the earlier broad replay from
2,460,779 parameters and 17.72 seconds to 412,067 and 6.38 seconds.

Extract the [Lean source packet](alternating-progression-through128-262136.tar.gz)
and run the following with the Formal Conjectures revision pinned in the
replay tool:

```sh
python3 replay_harmonic_262136.py /path/to/formal-conjectures \
  --target AlternatingParameters262136 --jobs 4
python3 alternating_progression_finite_262136.py 128 --workers 18
```

`OMA.AlternatingParameters262136.bounds` uses the three standard Lean
axioms only. The finite script is separate from that Lean declaration.
