# How many odd primes would a large A245212 exception need?

Let \(\tau(n)\) and \(\sigma(n)\) be the number and sum of the positive
divisors of \(n\). The OEIS A245212 equality can be written
\(2n\tau(n)=\sigma(n)+\sum_{d\mid n}d\tau(d)\). Let \(r\) count the
distinct odd primes dividing a positive solution. For \(r\ge 5\),

    n ≤ 2^[2^[2^(410(r+2)²)]].

There is no restriction on the sizes of the prime bases or their
exponents, including the exponent of 2. Let \(N_0\) be the sum of the
five existing fixed-rank bounds for ranks 0 through 4 (the term for 0
can be omitted; the formal definition includes it). Any solution above
\(N_0\) with at least one odd prime factor therefore satisfies

    log₂ log₂ log₂ n ≤ 410(r+2)².

The displayed inequality follows by taking ordinary real logarithms in
the height bound. The source also gives the inequality with each
logarithm rounded down. Powers of two satisfy the original equality
and must be excepted. The estimate gives a lower bound on how quickly
an unbounded sequence of exceptions would acquire new prime divisors.
Its constants are too large for an exhaustive search.

**Proof.** The previous fixed-rank argument bounds the largest exponent
length \(L=1+\max_{p\ {\rm odd}}v_p(n)\) by explicit functions of
\(r\). These include a threshold for separating the two largest powers,
and a bound from a remaining equation in which one prime base is retained
and the other factors are evaluated exactly or approximated by dropping
the dependence on their bases. We estimate the growth of these functions.

1. Fix \(z\ge\max(4,x)\) and set \(D_r=2^{8(r+1)^2}\). The innermost
   local product recurrence at rank \(n\) and input \(A\) costs at most
   \([4(A+1)]^{4^n}\). A bound \(z^D\) for the one-sided cofactor gap
   polynomial at one rank becomes at worst \(z^{64D(r+1)4^{r+1}}\)
   for the next. The exponents \(D_r\) dominate this recurrence.
   Summing through rank \(r\) bounds the cofactor envelope at \(x\) by
   \(z^{2D_r}\).
2. The polynomial \(F_r\) in the remaining equation has nonnegative
   integer coefficients. Substituting \(4\) in its composition gives
   \(F_r(4)\le4^A\), where \(A=2^{24(r+1)^2}\). Since a nonzero
   leading coefficient is at least 1, this bounds both \(\deg F_r\le A\)
   and \(F_r(1)+1\le2^{2A+1}\). Substituting these estimates in the cutoff
   for that equation gives at most \(2^{32t^3}\) whenever \(t\ge A\)
   and the cofactor-height exponent is at most \(t\).
3. Set \(B=2^{8(r+2)^2}\). The cofactor-height exponents used by the
   small and large dyadic-order arguments are both at most \(B^7\);
   the independent scale threshold is at most \(2^{B^{15}}\).
   Both cutoffs for the retained prime are at most \(2^{B^{22}}\).
   Adding these bounds and the fixed lower cutoffs gives \(L\le2^U\)
   with \(U=2^{200(r+2)^2}\) for \(r\ge5\).
4. The odd part of \(n\) has at most \(L^r\le M=2^{U^2}\) divisors.
   The prior divisor-count argument bounds both the dyadic exponent
   and the odd cofactor from their divisor count \(t\). For \(t\le M\)
   the resulting product is at most \(2^{M^8}\). Summing over at most
   \(M+1\) possible counts gives \(n\le2^{M^9}\). Finally
   \(9U^2\le2^{410(r+2)^2}\), giving the three powers of two above.

**Lean.** The archive contains the original fixed-rank bounds and their
dependencies. The new estimates are in RankEnvelopeGrowth245212,
RankMixedCost245212, RankLengthGrowth245212, and RankDivisorGrowth245212.
In OMA.RankUniformInteger245212, the theorem original handles ranks
at least five, all_ranks bounds all exceptions including the four small
ranks, iterated_log gives the integer-logarithm statement, and rank_lower
states the resulting lower bound on the odd rank using integer square root.
