# Two exponential requirements at the exceptional dyadic order

Let $n=2^kp^aq^br^d$ satisfy the [A245212](https://oeis.org/A245212) divisor equation, with odd primes $p<q<r$ and $a,b,d>0$. For $p\ge 2^{22}$,

$$k=p-1,\qquad 2^p\le q^{60},\qquad 2^p\le(a+1)^{61}.$$

At the stated threshold, this already requires at least 21,044 decimal digits in the middle prime $q$ and at least 20,699 in the exponent length $a+1$. The exponents 60 and 61 are explicit upper estimates on the powers in the proof, not conjectured optimal constants.

## Obtaining the integer pole

The [off-boundary cutoff](adaptive-cutoff-245212.md) forces $p=k+1$. Put $Z=2^p$, $T=a+1$ and $S=(p-1)T$. The [endpoint window](dyadic-endpoint-window-245212.md) gives $S\le2q$, $q\le16S^3$, and $q\le16S$ if $2T\le Z$. In particular $T\le q$. The earlier [second-prime height](dyadic-prime-length-height-245212.md) bounds $n$ by $q^{q^{1800}}$. More generally, a bound $n\le q^{q^J}$ gives $b,d\le q^J$, hence the three-prime adaptive estimate gives

$$2^p<q^{24(2J+7)+1}.$$

Starting from $J=1800$ gives $2^p<q^{86569}$. At $p\ge 2^{22}$, $p^{173138}<2^p$ (verify at $2^{22}$ and then double), so $q>p^2$. Consequently $a\ge192$: otherwise $2T\le Z$ and $q\le16S<p^2$. Also $p^a\ge q^{12}$: use $q\le[p(a+1)]^4$, $(a+1)^4\le2^a$ and $p\ge 2^{16}$.

Suppose $Z\ge q^{60}$. For $h=2^{p-1}p^a$, write $H=2h\tau(h)$ and $G=H-W(h)$, with $W(h)=\sum_{u\mid h}u\tau(u)$. Here $G>0$, and the rational approximation of $H/G$ from the earlier height proof takes the integer value $S$. In precise terms $SG\le H$ and $16(S+1)^2(H-SG)<G$. Neither $q=S$ nor $qr=S(q+r-1)$ can hold: $p-1,T<q$, so neither $q$ nor $r$ divides $S$; the second equality would make $r$ divide $q-1$. Integer separation therefore gives

$$1+\min(b,d)\le64(S+1)^3,\qquad b+1\le8(S+1)q\ \text{or}\ r\le4(S+1)q.$$

Since $S\le2q$, we can adjoin a prime power with base at most $q^3$ and exponent at most $q^4$ to $h$. The resulting cofactor is at most $B=q^{5q^4}$. For the one remaining prime power the [last-prime bound](dyadic-prime-length-height-245212.md) gives $n\le4B^7\le q^{q^5}$. The estimate above with $J=5$ gives $2^p<q^{409}$, also true immediately if $Z<q^{60}$.

## Ignoring scales above the budget

Now $q>p^4$ by the same dyadic comparison. If $a<1024$ the linear endpoint window would give $q\le16p\cdot1024<p^2$, so $a\ge1024$. We in fact have $p^a\ge q^{61}$: $q\le[p(a+1)]^4$, $(a+1)^{16}\le2^a$, and $p\ge2^{22}$ give $p^{244}(a+1)^{244}\le p^a$.

If $q^{60}<Z$, the integer-pole bound gives $b,d\le q^5$. Apply the seeded adaptive budget with $p,q$ known in advance, and with $p^a$ ignored, since it exceeds the entire proposed budget $q^{60}$. Whenever $b>60$, also ignore $q^b$; otherwise its length costs at most 61. Do the same for $r^d$. The base $r$ remains an unresolved scale. The table gives the initial budget exponent (base $q$), the growth factor from unresolved scales, and the final upper exponent:

| Terminal exponents at most 60 | Initial exponent | Growth factor | Final exponent |
| --- | ---: | ---: | ---: |
| Neither | 14 | 3 | 42 |
| One | 9 | 6 | 54 |
| Both | 4 | 12 | 48 |

For these bounds use $T\le q$ and $256\cdot61^2p^3\le q$. Every ignored scale exceeds $q^{60}$. Integer separation now gives $2^p-1<q^{60}$, contradicting $q^{60}<Z$.

If $2T\le Z$, the linear window gives $Z\le[16(p-1)T]^{60}$. Here $T\ge[16(p-1)]^{60}$: otherwise $Z\le[16(p-1)]^{3660}\le p^{7320}<2^p$. Thus $2^p\le T^{61}$. If $2T>Z$ then $Z<T^2$ already. The theorem leaves open whether the required primes and exponents can satisfy the divisor equation together.

## Kernel replay

`dyadic-exponential-progression-245212.tar.gz` contains the local Lean source dependencies and the replay driver for `OMA.AdaptiveBoundarySixty245212.progression`. The pin is Formal Conjectures `9097e2f90e66d2f6244209cb1c07f7120d17ec53` (Lean 4.33.1). The final theorem uses only `propext`, `Classical.choice`, and `Quot.sound`.
