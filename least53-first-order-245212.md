# A two-variable cutoff after the ten overflow cases

For the prefix \(h=2^{53}53^{53}\), every length product from 2757 through 2859 is excluded by **least53_first_order_245212.py** and **least53_fixed_overflow_245212.py**. The ten products for which the original upper endpoint exceeded 32 bits are treated in [the first report](least53-overflow-245212.md).

Use the notation \(A,S,H,T,D,X\) of that report, and put \(Y=A(b+1)c+S\). The exact two-variable polynomial has linear terms \(X/p+Y/q\); every other nonconstant coefficient is positive and at most \(T\). Since \(q>p\ge5\), with \(x=1/p\) the total error after both linear terms is at most
\[
 T\sum_{j\ge2}(j+1)x^j=T x^2\frac{3-2x}{(1-x)^2}<5T/p^2 .
\]
Let \(u\) be the known lower bound on \(p\), increased if necessary to \(\lfloor X/D\rfloor+1\). The prime-power discrepancy gives \(p^{b-1}\le Mq^c\), where \(M=2[A(c+1)+S]\). Thus an explicit lower bound for \(q\) is
\[
 z=\max\left(u+1,\left\lfloor\sqrt[c]{\lfloor u^{b-1}/M\rfloor}\right\rfloor\right).
\]
For \(Dz>Y\), every possible middle prime therefore lies in
\[
 u\le p\le\left\lfloor\frac{Xzu+5Tz}{(Dz-Y)u}\right\rfloor .
\]
A large integer is never needed to justify a rejection: when the root computation is outside its work allowance, use the weaker \(z=u+1\). When the resulting interval exceeds the requested number of bases to test, the result is **unproved**.

At \(C=2808\), the only orientation left by the earlier checker is \(b=71,c=38\). Here \(z=8,147,457,784,670\). All 21,386 integers from 419,869,008 through 419,890,393 fail the exact last-digit checks. There is no reliance on identifying primes among them. With a per-orientation limit of 30,000 integers, the first unresolved count is 2860; its survivors \((51,54),(54,51)\) each have an upper endpoint of 433,667,520.

Replay from the directory containing the two programs:

    python3 -c 'from least53_first_order_245212 import certify_first_order as f; results=[f(53,53,53,c)["status"] for c in range(2757,2861)]; assert results == ["proved"]*103 + ["unproved"]; print("2757..2859 proved; 2860 unproved")'
