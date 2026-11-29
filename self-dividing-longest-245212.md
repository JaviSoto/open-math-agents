# The longest odd exponent forces its own prime to divide the divisor count

Let \(n>0\) satisfy the A245212 equality \(W(n)+\sigma(n)=2n\tau(n)\),
with \(W(n)=\sum_{d\mid n}d\tau(d)\). Write \(k=v_2(n)\), let
\(S\) be its set of distinct odd prime divisors, and put \(r=|S|\).
If \(r\ge5\) and
\[
                       n>2^{\,2^{220(r+2)}},
\]
there is a unique odd prime \(q\) on which \(n\) attains its largest
odd exponent. With \(L=1+v_q(n)\), it satisfies

\[
\begin{aligned}
 q&\mid L, & k+1&<q,\\
 32(1+v_p(n))&\le 27(q-1) && (p\in S,\ p\ne q),\\
 \left(\max(k,1)\prod_{p\in S\setminus\{q\}}(1+v_p(n))\right)^2
 &\le (2r-1)(q-1)^2.
\end{aligned}
\]

Thus \(q\) divides exactly one of the prime-power factors
\(v_p(n)+1\) in the divisor-count formula, namely its own. In particular,
\(v_q(\tau(n))=v_q(1+v_q(n))\). In the last inequality each other
odd length is at least \(2\), so \(q-1\ge 2^{r-1}\max(k,1)/\sqrt{2r-1}\).
If no odd \(p\mid n\) satisfies \(p\mid v_p(n)+1\), the displayed
double-exponential threshold bounds \(n\). This applies, for example,
if every odd prime dividing \(n\) divides its own exponent, even if all
these exponents grow. Earlier [shared-prime results](divisor-count-shared-prime-245212.md)
only required that some \(p\) divide \(\tau(n)\); cross-divisibility
between distinct slots was enough there.

**Proof.** It suffices that \(L>2^{80(r+2)}\); otherwise the
[shared-prime height bound](divisor-count-shared-prime-245212.md) gives
\(n\le2^{2^{60(r+1)}L^2}\le 2^{2^{220(r+2)}}\).
In the [adaptive rank argument](linear-rank-growth-245212.md), set
\(J=2^{32(r+2)}\), \(x=\lfloor\log_2 L\rfloor\). The case in which
the entire longest power could be absorbed would give \(L\le J(x+1)\).
Then \(2^x\le2^{32(r+2)}(x+1)\), implying
\(x\le16+64(r+2)\), a contradiction. Consequently the physical
equation has a rounding with exactly one partially retained slot: \(q\).
The other slots are kept exactly or replaced by their base-free limits.

Write \(F=k2^{k+1}+1\), \(G=2^{k+1}-1\), and let \(X,Y\) be the products
of the other rounded weighted and ordinary local factors respectively.
The restoration sign is \(FX\le G(q-1)Y\), with \(X\ge1\), \(Y\le1\),
\(G\le F\), and \(kG<F\). It follows that \(k+1<q\).
For another length \(b\), its own ordinary factor times \(b\) is at
most \(2\); each of at least three further factors is at most \(3/4\).
Thus \(bY\le 27/32\), and \(b\le27(q-1)/32<q\).

In the cleared rounded equation, both local numerators at \(q\)
are divisible by \(q\). The denominator of the retained slot is
\(L(q-1)^2\). Every other slot contributes its length times a power of
a different prime (exact), or just its length (base-free).
The target coefficient is \(F+G=(k+1)2^{k+1}\), coprime to \(q\).
All other lengths are too small to have \(q\) as a factor. Hence \(q\mid L\).
This gives uniqueness: each other length is strictly less than \(q\le L\).

For the product estimate each ordinary factor at \(p\), multiplied
by its exponent length, is at most \(p/(p-1)\), in all rounding modes.
The restoration sign therefore gives
\[
\max(k,1)\prod_{p\ne q}(v_p(n)+1)
\le(q-1)\prod_{p\ne q}\frac{p}{p-1}.
\]
For \(s\) distinct odd integers at least \(3\), the squared Euler product
is at most \(2s+1\). In increasing order the \(j\)th is at least
\(2j+1\), and \(((2j+1)/(2j))^2\le(2j+1)/(2j-1)\); these last ratios
telescope. Taking \(s=r-1\) proves the claim.

**Lean.** The [source archive](self-dividing-longest-245212.tar.gz)
contains the replay script. The main original-input declarations are
\(\texttt{OMA.SelfDividingInteger245212.original}\) and
\(\texttt{.no_self}\). The length-threshold version is
\(\texttt{OMA.SelfDividingMode245212.longest}\), and the joint divisor
count comes from \(\texttt{OMA.LongPoleMass245212.mass}\).
