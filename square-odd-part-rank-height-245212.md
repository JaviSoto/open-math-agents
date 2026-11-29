# A rank-uniform height for square odd parts in A245212

Let `n=2^k m>0` satisfy the original divisor equality of A245212.
If `m>1` is an odd square with `r` distinct prime factors, then

    n ≤ 2^[20 · 2^(24(r+1)) · (k+1)]     and     n ≤ 2^[2^(60(r+1))].

In particular `r ≥ (log₂ log₂ n)/60−1`. Pure powers of two are solutions
and are excluded by `m>1`. The conclusion does not assume that the base
primes, exponents, or dyadic order have already been bounded. It gives a
height, not an exclusion of all nontrivial squares.

**A parity obstruction at every approximate score.** Write
`W(h)=Σ_{d|h} d τ(d)`, and let `F=W(2^k)=1+k2^(k+1)`,
`G=σ(2^k)=2^(k+1)−1`. The divisor equation gives the normalized equality
`F ΠX_i+G ΠY_i=F+G`, where the exact local values for `p^e∥m`
are `X=W(p^e)/D, Y=σ(p^e)/D, D=(e+1)p^e`. The earlier square-to-fourth
theorem gives `4|e` at every odd prime. Replace a local triple of integers
(denominator, X numerator, Y numerator) by one of:

| Mode | Denominator | X numerator | Y numerator |
|---|---|---|---|
| exact | `(e+1)p^e` | `Σ_{j=0}^e (j+1)p^j` | `Σ_{j=0}^e p^j` |
| retained base | `(e+1)(p−1)²` | `p((e+1)(p−1)−1)` | `p(p−1)` |
| dropped base | `e+1` | `e+1` | `1` |

Every X numerator is odd: in the exact mode the number of odd summands is
`1+e/2`. A retained base makes both the total denominator and total Y
numerator even. The cleared equality is therefore impossible because F
is odd. If there is no retained base but at least one dropped base,
restoring a dropped coordinate increases the score strictly (by at least
`F/(2p)`), and restoring an exact coordinate does nothing. Thus an
approximation equal to the physical score must be exact everywhere.

**Adaptive bound.** Put `B=4(r+1)2^r(F+G)Π(e_i+1)`. Start with budget B.
When a base `p` is within budget, multiply the budget by `p²`; when a
prime power `p^e` is within budget, multiply by `p^e`. Each of the 2r
slots can be absorbed at most once. At termination all unselected
scales exceed the final budget N, and `N ≤ B^(6^r)`. Select the exact
mode if the prime power was absorbed, retain a base if only that base
was absorbed, and otherwise drop it. If this approximation were not
exact, its integer discrepancy would have magnitude at least one. The
local error estimate for an omitted scale bounds N by
`2r 2^r (F+G)` times the approximate denominator. That denominator
is at most `Π(e_i+1)·N/B`. This contradicts the choice of B. All powers
were absorbed, giving the physical bound

    m ≤ [4(r+1)2^r (k+1)2^(k+1) Π(e_i+1)]^(6^r).

**Removing unknown exponents.** Set `E=max e_i`, `K=k+1`,
`S=2^(8(r+1))`. Then `2^E≤m≤2^(SK)(E+1)^S`. The elementary
absorption fact `2^x≤2^a(x+1)^t ⇒ x≤(4t)²+2a` follows by setting
`s=⌊√x⌋`: if `s≥4t`, then `(x+1)^(2t)≤2^(4st)≤2^x`, and squaring
the given inequality proves the assertion. Hence `E≤18 S²K` and
`n≤2^(20 S³K)`. When `k≥8` the earlier dyadic approximation bound gives

    2^k ≤ [8(r+1)2^r K (E+1)^r]^(6^r) ≤ 2^(21 S³) K^(2S).

Another absorption gives `k≤106S³`, which also holds for `k<8`.
Finally `20S³(k+1)≤2140S⁶≤2^(60(r+1))`.

The principal Lean declaration is `OMA.SquareRankInteger245212.original`.
The paper's two earlier inputs are the dyadic lifting lemma
`OMA.DyadicPower245212.square_root_is_square` and the unseeded scale
estimate `OMA.AdaptiveRankGap245212.unseeded`. Both are included as Lean
source in the accompanying archive.
