# A height in the least odd prime across all three dyadic regimes of A245212

For odd primes $4096\le p<q<r$, positive integers $a,b,d$ and $k\ge3$, every solution $n=2^kp^aq^br^d$ of $W(n)+\sigma(n)=2n\tau(n)$ satisfies
$$ n\le 2^{2^{p^{13}}},\qquad W(n)=\sum_{e\mid n}e\tau(e). $$
The bound depends only on the least odd prime. In the regions [$p\le k$](dyadic-moving-height-245212.md) and [$p=k+1$](dyadic-endpoint-height-245212.md) stronger bounds were proved separately. This note supplies the remaining case $p\ge k+2$.

### A short power above the boundary

For $p\ge k+2$, the following more informative alternative holds:
$$
q\le p^3,\qquad
a+1\le p^9\quad\text{or}\quad
\left\{\begin{aligned}
1+\min(b,d)&\le p^{10},\\
b+1&\le p^6\quad\text{or}\quad r\le p^6.
\end{aligned}\right.
$$
In particular one of the three odd factors $s^e$ has both $s\le p^6$ and $e\le p^{10}$. For a fixed $p$ this reduces the search to finitely many such factors before either of the other odd primes is chosen.

Set $Z=2^{k+1}$, $P=p^a$, $T=a+1$, $h=2^kP$, $H=2h\tau(h)$, $G=H-W(h)>0$, $m=(k+1)(p-1)$ and $v=p-k-1>0$. The earlier three-prime Euler estimate gives $p<3k$. The next-prime inequality gives $qv\le16m$, so $q\le16p^2\le p^3$. Suppose $a+1>p^9$. Both $T$ and $Z$ exceed or equal $p^9$: the dyadic estimate follows from $2^k>2^{26}k^{63}$ for $k\ge1024$.

Using $(p-1)W(P)+\sigma(P)=pTP$ gives the exact signed error
$$
vH-mG=(k+1)\big[(p-1)W(P)-k Z\,\sigma(P)\big].
$$
Since $W(P)\le2TP$, $\sigma(P)\le2P$, and $H=(k+1)TZP$, the factor $F=64m(m+1)^2$ satisfies $F|vH-mG|\le H$: indeed $4F(p-1)\le Z$ and $4Fk\le T$ follow from $m\le p^2$. Hence $H\le2mG$ and $16(m+1)^2|vH-mG|\le G$.

The rational $m/v$ equals neither $q$ nor $qr/(q+r-1)$. In the first case $q\mid m$, and in the second $r\mid m$ because $r\nmid q+r-1$. Both are impossible: all prime factors of $m=(k+1)(p-1)$ are smaller than $q$. The two-sided form of the [integer separation argument](dyadic-rational-height-245212.md) therefore applies despite the two error terms having opposite signs. Restoring the prime-power divisor sums yields, for $S=2vm\le2p^3$,
$$
1+\min(b,d)\le64S^3,\qquad b+1\le8Sq\quad\text{or}\quad r\le4Sq .
$$
This proves the displayed alternative.

### From one short power to the full height

Multiplying the dyadic factor by the controlled odd power gives a cofactor bounded by $B=p^{p^{11}}$. At most two odd prime powers remain, both coprime to this cofactor. The [two-free-extension result](two-free-extensions-245212.md) bounds $n$ by its explicit monotone envelope at $B$. The new numerical estimate $\operatorname{envelope}(B)\le 2^{B^{220}}$ holds for every $B\ge4096$, by bounding the finite sums, products, maxima and powers in its definition. Finally $B^{220}=p^{220p^{11}}\le 2^{p^{13}}$.

For $p\le k$ the earlier bound $p^{p^{128}}$ is below the stated height. At $p=k+1$ the corresponding bound is $2^{2^{30p}}$. None of these upper bounds asserts that a nontrivial solution exists.

### Replay

The main declaration is OMA.DyadicAllHeight245212.original. The short-factor alternative is OMA.DyadicHighHeight245212.atom and the estimate for the two-prime envelope is OMA.DyadicTwoFreeScale245212.bound.

The [source archive](dyadic-all-height-245212.tar.gz) contains 112 Lean files (SHA-256 `69b8435f8e6b6ab8881de018217b18a45fad95b14164a8e319cd822ebe7aa73d`). In the pinned Formal Conjectures checkout, run `lake env python3 /path/to/lean_source_bundle_245212.py --archive /path/to/dyadic-all-height-245212.tar.gz --workers 2`. The final axiom audit reported only `propext`, `Classical.choice`, and `Quot.sound`.
