# A four-million cutoff for the least odd prime and the dyadic order

Let $n>0$ satisfy the [A245212 divisor equation](https://oeis.org/A245212). If $n$ has exactly three distinct odd prime factors, then **its least odd prime is below 4,194,304 and its exponent at 2 is below 4,194,303.** This applies at every size of $n$. It counts neither as an exclusion of all three-prime solutions nor as a bound of four million on $n$ itself.

Write $n=2^k p^a q^b r^d$ with $p<q<r$, let $T=a+1$, $B=b+1$, $D=d+1$, and put $Z=2^p$. The [off-boundary theorem](adaptive-cutoff-245212.md) already bounds both $p,k$ when $p\ne k+1$. The following argument rules out the remaining boundary $p=k+1$ when $p\ge2^{22}$.

## Why rounding the least prime always changes the physical score

Let $f=W(2^k)$ and $g=\sigma(2^k)$, where $W(v)=\sum_{u\mid v}u\tau(u)$. Then $f+g=pZ$ and $f=kg+p$. In the normalized equation $f\prod X_s+g\prod Y_s=f+g$, each prime power $s^e$ has three possible treatments: keep its moments exact, use leading terms at fixed prime $s$, or use limits at infinite base. In this argument the $p$ slot always uses the leading terms at fixed $p$; there is no restriction on the other two choices.

Restoring the exact moments of $s^e$ from its fixed-prime approximation changes the score by exactly

$$\frac{f X_{\rm other}-g(s-1)Y_{\rm other}}{(e+1)(s-1)^2s^e}.$$

The two products of complementary factors satisfy $X_{\rm other}\ge1$ and $0\le Y_{\rm other}\le1$. Each individual $Y$ factor for $u^t$ is at most $2/(t+1)$ in all three treatments. Thus restoring $p^a$ gains at least $1/V$, where $V=T(p-1)^2p^a$. Restoring a slot treated at infinite base never lowers the score.

Suppose the rational approximation nevertheless equals the integer target. The [retained-prime divisibility bound](adaptive-cutoff-245212.md) then forces each prime $s$ using the fixed-prime approximation to satisfy $s\le\max(p,T,B,D)$. Indeed, take the largest such prime. Both cleared numerators contain it. It divides neither the dyadic power nor any of the other primes' exact powers, and a factor of the form $u-1$ from a retained denominator is smaller than it. So it divides one of $p,T,B,D$.

The [endpoint window](dyadic-endpoint-window-245212.md) gives $(p-1)T\le2q$; in particular $q\ge a+66$. Each retained terminal prime $s\in\{q,r\}$ must therefore be covered by $B$ or $D$. If the *other* terminal exponent length covers $s$, then $4(s-1)<kT(e_{\rm other}+1)$; the formula above makes restoration of $s$ positive. If its *own* exponent length covers $s$, then $e\ge q-1\ge a+65$. Since [$g<Z\le q^{60}$](dyadic-exponential-progression-245212.md), $2gV\le q^{a+64}<s^e$. Its possible loss is at most $g/s^e<1/(2V)$. Hence the two terminal restorations together cannot cancel the definite gain $1/V$. The argument applies in every restoration state and also when a terminal prime power was kept exact (zero change). An exact rational approximation is impossible.

## A denominator bound using only three adjustable scales

Seed the physical approximation with the bases $p,q$ and the budget $H=64(f+g)TBDp^2q^2$. The only adjustable scales are now $r,q^b,r^d$. Whenever one falls below the current budget, include its denominator factor: $r^2$, $q^b$, or $r^d$, respectively. The final budget $N$ is at most $H^{3\cdot2\cdot2}=H^{12}$ and every adjustable scale still omitted exceeds $N$. The initial bounds give $H\le q^{4096}$: use $Z\le q^{60}$, $T\le q$, and $b,d\le q^{1800}$ from the [second-prime height](dyadic-prime-length-height-245212.md).

If $p^a>N$, the approximation error multiplied by its denominator is less than one: the three local error estimates cost at most $48(f+g)$ times the denominator, whereas $N$ covers at least $64(f+g)$ times that denominator. The preceding argument shows this error cannot vanish, contradicting integer separation. Consequently $p^a\le H^{12}\le q^{49152}$.

On the other hand, $Z\le T^{61}$ and $q\le Z^{21}$. These give $q^{65536}\le T^{83,951,616}\le 2^a\le p^a$. For the middle inequality, $a\ge2^{34}$ follows from $p\ge2^{22}$ and $2^p\le T^{61}$. Verify the polynomial-to-exponential bound at $a=2^{34}$ using $2^{34}+1<2^{35}$, then propagate it using $(v+1)^d\le2v^d$ for $v\ge2d$. Since $q>1$, the bounds with exponents 49,152 and 65,536 contradict each other.

## Replay

`dyadic-rank-three-cutoff-245212.tar.gz` supplies the local Lean sources and its replay driver at Formal Conjectures revision `9097e2f90e66d2f6244209cb1c07f7120d17ec53` (Lean 4.33.1). The factorized statement is `OMA.AdaptiveLeastPrimeCutoff245212.original`; the integer statement is `OMA.AdaptiveIntegerCutoff245212.original`.
