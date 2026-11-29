# How much of an A245212 solution can lie in fourth powers?

Let `n=h·∏ p_i^e_i` satisfy A245212's divisor equality, with h positive,
the selected primes odd, distinct and coprime to h, and every selected
exponent a positive multiple of four. There is no restriction on the
prime divisors or size of h. Write `r` for the number of selected primes,
`W(h)=Σ_{d|h} d τ(d)`, and

    d = max(v₂(W(h)) − v₂(σ(h)), 0).

If **no nonempty subset** of the r integers `v₂(p_i−1)` sums to d, then

    n ≤ (2h)^[20 · 2^(16(r+1))].

In particular, if `v₂(W(h))≤v₂(σ(h))`, every odd prime qualifies.
For arbitrary h, all primes `p≡1 mod 2^(d+1)` qualify together.
The subset criterion also allows smaller valuations, for instance when
their total is below d or their common divisor does not divide d.

**An unconditional statement on the input n.** For any positive solution,
compute d from n rather than h. Strip the *whole prime power* at every
odd prime p whose exponent is divisible by four and whose `v₂(p−1)>d`;
let h be the remaining cofactor. The two valuations defining d are
unchanged by this operation. Hence the displayed inequality holds for
this explicit h. If no powers qualify, it gives no additional information.
The criterion is effective and does not assert that all possible
complements are excluded.

**Proof.** Normalize each fourth-power factor as in the
square-odd-part rank height: the local denominator D and the signed
score numerators X and Y are either the exact moments, the leading
moments at the retained base p, or the dropped moments. All three X
numerators are odd. At exact and dropped coordinates D and Y are odd.
At a retained base the 2-adic orders of D and Y are respectively
`2v₂(p−1)` and `v₂(p−1)`. Consequently when `V` is the sum of
`v₂(p−1)` over the retained bases, the orders of the three *global*
integers D, X, Y are exactly `2V,0,V`.

Set `f=W(h), g=σ(h), T=2hτ(h)`. The original divisor equality is the
exact cleared relation `TD=fX+gY`. At the all-exact mode this implies
`v₂(T)≥min(v₂(f),v₂(g))`. If a mixed mode with V>0 also satisfies that
relation, the three orders there are `v₂(T)+2V, v₂(f), v₂(g)+V`.
If the last two differed, their minimum would be strictly smaller than
the first. Thus `v₂(f)=v₂(g)+V`, and V=d. This is the claimed subset
condition. A nonexact mode with no retained prime only drops bases;
restoring any dropped base strictly increases the score, so that mode
cannot give the exact target either.

The same adaptive base/power selection now captures every prime power and
gives `m=n/h ≤ [4(r+1)2^r(f+g)Π(e_i+1)]^(6^r)`. Write
`x=⌊log₂ m⌋, K=1+⌊log₂ h⌋, S=2^(8(r+1))`. Elementary divisor bounds
give `f+g≤2h³`; also every exponent is at most x. Thus
`2^x≤2^(SK)(x+1)^S`. Squaring and applying the square-root absorption
lemma yields `x≤16S²+2SK`, and
`h m≤(2^K)^(20 S²)≤(2h)^(20 S²)`.

**Lean.** `OMA.FourthPhysicalOrder245212.resonance` proves the exact
identity for a retained set, `OMA.FourthCofactorHeight245212.finite_sum`
the general polynomial height, and
`OMA.FourthCofactorInteger245212.original` the canonical statement for n.
The archive includes the source for these and their dependencies.
