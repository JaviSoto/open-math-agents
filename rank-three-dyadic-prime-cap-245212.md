# The least prime is between half and three times the dyadic order

Suppose `2^k p^a q^b r^c` satisfies A245212, with `2 < p < q < r` prime, `a,b,c > 0`, and `k ≥ 3`. Then `k/2 < p < 3k`, and `k ≥ p` implies `a ≤ p`.

For the upper bound, the exact dyadic moment is `W(2^k) = k·2^(k+1)+1`. The product of this moment and the three upper Euler factors `p/(p−1)`, `q/(q−1)`, `r/(r−1)` must be at least `(k+1)·2^(k+1)`. If `p ≥ 3k+1`, the next two odd primes are at least `3k+3` and `3k+5`. Substitution makes the product too small: with `x=3k+2`, the difference between `(k+1)(x−2)x(x+2)` and `k(x−1)(x+1)(x+3)` is `(x−2)(x+1)`. The remaining term is smaller because `2^(k+1) ≥ x+5`. Equality at `p=3k` is impossible since that number is composite.

For the other bounds, set `X(s,e)=W(s^e)/((e+1)s^e)`. The product `X(2,k)X(p,a)` is strictly less than 2, and each factor increases with its exponent. At `k=2p, a=1`, the product is already at least 2. At `k=p, a=p+1`, keeping just the three highest terms of `W(p^(p+1))` again makes the product at least 2. These last two bounds apply with any number of extra prime factors coprime to `2p`.

Lean 4.33.1 checked both `OMA.RankThreeDyadicPrimeCap245212.least_bound` and `.prefix_caps` with the three standard axioms. The [replay archive](rank-three-dyadic-prime-cap-245212.tar.gz) contains the complete source closure at Formal Conjectures revision `9097e2f90e66d2f6244209cb1c07f7120d17ec53`.
