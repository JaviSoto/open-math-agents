# At most 131,071 factors of two at odd rank three

Let $n>0$ satisfy the [OEIS A245212 divisor equation](https://oeis.org/A245212), and suppose that $n$ has exactly three distinct odd prime factors. Write $n=2^k p^a q^b r^d$ in increasing prime order. Then

$$ k<131072,\qquad p\le393212,\qquad p=k+1\ \Longrightarrow\ p<32768. $$

The exponents and the two larger primes may be arbitrary. These inequalities shrink the [earlier four-million cutoff](dyadic-rank-three-cutoff-245212.md); they do not decide whether any such $n$ exists.

## Away from $p=k+1$

Assume $k\ge131072$. The known inequalities $k<2p$ and $p<3k$ give $p\ge65536$. Use the adaptive rational approximation of the divisor equation, specifying the first two bases $p,q$ at the outset. Its starting denominator budget is

$$ H=256(k+1)p^2q^2 (a+1)(b+1)(d+1). $$

An exponent $e$ is called short in this argument if $e\le6200$. Always leave $r$ available to the approximation (a factor of degree 3 in the adaptive bound). Leave a prime power available only if its exponent is short (degree 2 per such power). Any omitted prime power automatically exceeds $p^{6200}$. Thus it suffices to bound $H^{3\cdot2^s}$ by $p^{6200}$, where $s$ is the number of short exponents. The [adaptive denominator estimate](adaptive-cutoff-245212.md) then gives $2^k<p^{6200}$.

If $p\le k$, previous bounds give $q\le p^{88}$ and $a,b,d\le p^{128}$. If $p\ge k+2$, the [off-boundary height](dyadic-uniform-envelope-245212.md) and middle-prime bound give $q\le p^3$ and $a,b,d\le p^{500}$. Since $256(k+1)\le p^2$, the exponent of $p$ needed for $256(k+1)p^2q^2$ is 180 or 10 respectively. Each short length costs at most one more power of $p$, and each long length costs at most 129 or 501. Multiplying by the adaptive degree gives:

| Number of short exponents | 0 | 1 | 2 | 3 |
|---|---:|---:|---:|---:|
| $p\le k$ | 1701 | 2634 | 3732 | 4392 |
| $p\ge k+2$ | 4539 | 6078 | 6156 | 312 |

All entries are below 6200. On the other hand, $(3k)^{6200}<2^k$ at $k=131072$ because $3k<2^{19}$ and $19\cdot6200<131072$. The inequality persists as $k$ increases: $(k+1)^{6200}\le2k^{6200}$ for $k\ge12400$. This contradicts $2^k<p^{6200}$ and $p<3k$.

## On $p=k+1$

Put $Z=2^p$ and $T=a+1$. The original endpoint identities give $(p-1)T\le2q$ and $q\le16(p-1)T$ whenever $2T\le Z$ and $16\le p^{a+1}$. The [physical-moment separation](dyadic-rank-three-cutoff-245212.md) can be used without a previously proved power bound on $Z$ in terms of $q$. For $p\ge4096$ and $a\ge8$ the lower window gives $q\ge a+p+6$; take the parameter $J=p$ and use $Z\le q^p$. The initial bounds $q\le Z^{21}$ and $b,d\le q^{1800}$ put the physical starting budget below $Z^{80000}$. Its adaptive degree is 12, so $2^a\le p^a\le 2^{960000p}$. For $a<8$ the resulting bound is immediate. In particular $T\le10^6p$, hence $2T\le Z$ and $q\le p^4$.

Now suppose $p\ge32768$. As above, doubling from $p=32768$ gives $p^{1800}<2^p$. Consequently $q^{60}<Z$. If $a<48$ the upper window also gives $q\le p^2$. Divide the argument according to $a$:

- If $a\le23$, retain $p^a$ exactly and apply the denominator estimate to the remaining scales. The far-from-$Z$ height gives $b,d\le q^{92}$. The portion $256pTp^2q^2p^a$ of the budget costs at most $q^{29}$. Declare a terminal exponent short if it is at most 768. The three possible total costs are respectively $3(29+2\cdot93)=645$, $6(29+93+1)=738$, and $12(29+2)=372$. Hence $Z\le q^{768}\le p^{1536}$.
- If $a\ge24$, then $q^{12}\le p^a$: use $q\le p^2$ for $24\le a<48$, and $q\le p^4$ above that. The rational separation at the integer $(a+1)(p-1)$ now gives $n\le q^{q^5}$. The [dyadic denominator comparison](dyadic-prime-length-height-245212.md) gives $Z<q^{409}\le p^{1636}$.

Both conclusions contradict $p^{1800}<Z$. This proves the endpoint bound; off the endpoint $p<3k$ gives $p\le393212$ (for $p<13$ the bound already holds).

## Verification

The archive **dyadic-rank-three-sharp-cutoff-245212.tar.gz** contains the sources. Its original-input declaration is **OMA.AdaptiveSharpCutoff245212.original**. The two component declarations are **OMA.AdaptiveOffScales245212.original** and **OMA.AdaptiveBoundaryBound245212.boundary**. To replay in the built Formal Conjectures checkout at revision **9097e2f90e66d2f6244209cb1c07f7120d17ec53** (Lean 4.33.1):

    lake env python3 /path/to/lean_source_bundle_245212.py --archive /path/to/dyadic-rank-three-sharp-cutoff-245212.tar.gz --workers 2
