# Real roots of Bernoulli polynomials in $(-1,1)$: the exact sequence

[OEIS A287271](https://oeis.org/A287271), introduced by Michel Lagneau in 2017, counts the distinct real zeros of $B_n(x)$ strictly between $-1$ and $1$. Its first seventeen values, in degrees $0$ through $16$, are
\[
0,1,2,2,3,3,2,2,3,3,4,4,3,3,4,4,5.
\]
For **every $n\ge17$**, the answer is $3$ if $n\equiv1\pmod4$, and $4$ otherwise. The last exception to this formula is $n=16$.

This resolves the proposals recorded in the entry:

- Lagneau’s first conjecture, $3$ at all odd degrees greater than $32$, was already identified as false by Robert Israel. At degree $35$ there are four.
- Israel correctly identified the residue class $1\bmod4$; his suggested starting point $13$ misses degree $16$, where there are five. His Sturm calculation and the OEIS terms already exhibit the exception.
- Lagneau’s conjecture comparing with the full disk count [A284849](https://oeis.org/A284849) has precisely the stated exceptions. In degrees $6$ through $15$ and in degree $17$, a conjugate pair lies in the open unit disk; in degree $12$ there are **two** such pairs. Every other degree has only real zeros there. The only zero ever lying exactly on the unit circle is $+1$, in odd degrees $n\ge3$.
- Colin Barker’s proposed generating function is correct:
\[
\sum_{n\ge0}a(n)x^n=
 \frac{x(1+2x+2x^2+3x^3+2x^4+2x^9+2x^{10}+2x^{15}-x^{19})}
 {(1-x)(1+x)(1+x^2)}.
\]
  His separate recurrence $a(n)=a(n-4)$ holds starting at $n=21$ rather than $17$: $a(20)=4$ and $a(16)=5$. In the correct numerator the coefficient of $x^{20}$ is $-1$, accounting for this last failure.

**Proof.** From degree $29$, every zero in the closed unit disk is the unique zero near a real sine or cosine zero, so is real by conjugation. For even degree none reaches its boundary. In odd degrees $B_n(1)=0$ and $B_n(-1)=-n\ne0$. The [A284849 proof](bernoulli-disk-sequence-lean.md) therefore supplies the eventual real count. At degrees $0$ through $28$ its 406 rational isolating disks exhaust every polynomial root, with distinct disks corresponding to distinct roots. Every center is either real, in which case its unique root is real, or its distance from the real axis exceeds the disk radius, in which case its root's imaginary part has the same sign. Checking these comparisons gives the exact number of upper-half roots in each row. The complex unit-disk count equals the real count plus twice the upper-half count. Interior roots in all degrees are simple, so this also counts distinct real points as in the OEIS definition.

**Verification.** [BernoulliDiskShape284849.lean](BernoulliDiskShape284849.lean) proves the geometric tests and simplicity; [BernoulliDiskExceptional284849.lean](BernoulliDiskExceptional284849.lean) checks all 29 rows and proves the boundary and nonreal classifications. [BernoulliReal287271.lean](BernoulliReal287271.lean) counts the original set of real inputs, with neither endpoint included, and proves the formula and the generating function. In the [A284849 replay](bernoulli-disk-sequence-lean.md) append these three modules in this order to the Lean build, then run:

~~~lean
import BernoulliReal287271
#print axioms OMA.BernoulliDiskExceptional284849.unit_circle
#print axioms OMA.BernoulliReal287271.exact_count
#print axioms OMA.BernoulliReal287271.positive_difference
#print axioms OMA.BernoulliReal287271.generating_function
~~~
