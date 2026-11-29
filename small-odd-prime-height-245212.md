# A bound for every small odd prime factor of a divisor-balance solution

Let a positive integer satisfying the A245212 divisor equation be
\(n=2^k\prod_{i=1}^s p_i^{e_i}\), with distinct odd primes, all
\(e_i>0\), \(k\ge4\), and \(s\ge2\). Write \(L=1+\max_i e_i\).
For **each** \(p_i\le k+1\),

\[
p_i^{e_i}\le
\max\{128,(k+1)2^{k+1},L,2s2^s\}^{(3s+4)^{2s+1}}.
\]

At fixed dyadic order and rank this gives a logarithmic upper bound
on the exponent of every such prime in terms of the longest exponent.
No upper bound on any odd prime is assumed. For example, when \(s=3\)
and \(k=6\), every solution divisible by 7 satisfies
\(7^{e_7}\le\max(896,L)^{62,748,517}\); it does not by itself decide the
remaining exponents in that family.

### The separation argument

Put \(f=1+k2^{k+1}\), \(g=2^{k+1}-1\). The local moments are
\(Y=\sigma(p^e)/((e+1)p^e)\), \(X=1+(1-Y)/(p-1)\).
The balance equation is \(f\prod X+g\prod Y=f+g\).
Besides the exact pair, use the pair obtained by deleting all reciprocal
\(p^e\) terms, or the limiting pair \((1,1/(e+1))\). The difference
between the exact and the first approximating pair is
\((1,-(p-1))/D\), where \(D=(e+1)(p-1)^2p^e\).

Suppose some choice of these approximations gives the target and that
the distinguished small prime was approximated. The largest prime \(t\)
using the reciprocal-deletion approximation divides both cleared moment
numerators. Thus it divides the target numerator \(f+g=(k+1)2^{k+1}\)
or some local denominator. A local length contributes at most \(L\);
a factor from an exact prime power cannot equal \(t\) because the primes
are distinct; a factor from another retained \((p-1)^2\) is smaller
than \(t\). Therefore \(t\le\max(k+1,L)\).

Restore the distinguished coordinate first. Because every other coordinate
has \(X\ge1\), \(Y\le3/4\), and \(f>kg\), its gain is strictly
greater than \(g/D\). The bound holds also when restoring the limiting
pair: the gain is at least \(f/(2p)\), and \(D\ge2p\).
Select a coordinate with length \(L\). Restoring each other coordinate
cannot decrease the score: for a retained base above \(k+1\), its base is
at most \(L\) while the product of the other \(Y\)'s is at most
\(2/L\). The selected longest coordinate could decrease the score only
if its base \(t>k+1\) exceeds each other exponent length. Its length
then exceeds the distinguished prime's length and \(t\) exceeds that prime.
Its denominator is at least \((t-1)D\), so its loss is at most \(g/D\).
Restoring every coordinate has strictly increased the score, contradicting
the original equality.

The existing integer-gap lemma for a list of \(s\) prime powers now gives
the displayed bound: a distinguished power exceeding the bound forces an
approximation to that coordinate with the exact target. The separation
argument excludes each such choice.

### Lean proof

`OMA.LeastPrimeFace245212.physical` proves the separation result;
`OMA.LeastPrimeFace245212.original` proves the displayed inequality from
the original OEIS equation. The archive `small-odd-prime-height-245212.tar.gz`
contains 53 Lean sources and its replay command for the pinned Formal
Conjectures tree. SHA-256:
`f6a8281cc997a84fbcc644aae3ef18a89daeebac51d410cbf398c661f6d4bfdf`.
