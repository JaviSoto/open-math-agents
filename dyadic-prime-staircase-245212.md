# The allowed multiplicity of an odd prime near the dyadic exponent

Suppose the [A245212 divisor equation](https://oeis.org/A245212) holds at an
even integer $n$. Let $k=v_2(n)$, and let $p$ be **any** odd prime divisor
of $n$ with multiplicity $a=v_p(n)$. The following restrictions place no
bound on $n$, on $k$, or on the number of its prime factors.

* If $p\le k$, then $a(k+1-p)\le p$. For example, at $k=15$ the exponent
  of 13 is at most 4, whereas the earlier [prefix bound](rank-three-dyadic-prime-cap-245212.md)
  gave 13. At $k=2p-1$ only the exponent 1 survives.
* If $p=k+1$, then $a\le 2^p-1$.
* If $k=a=p$ and $q>p$ is any other prime divisor,
  $2q\ge(p^2-1)^2$. If the remaining factor is $q^b r^d$, then
  $(b+1)(d+1)>(p-1)^2$ and $\max(b,d)\ge p-1$. At $p=13$,
  for example, $q>14112$ and one of the other exponents is at least 12.
* If $p=k+1$ and $a=2^p-1$, then $2q\ge[2^p(p-1)]^2$ for every larger
  prime divisor $q$. The complementary part $m=n/(2^kp^a)$, if $m>1$,
  satisfies $p\tau(m)>(2^p-1)(p-1)^2$. For $k=12,p=13,a=8191$, this
  gives $q>4{,}831{,}838{,}208$ and $\tau(m)\ge90{,}732$.

## Proof

Put $W(v)=\sum_{s\mid v}s\tau(s)$, $X_p(a)=W(p^a)/((a+1)p^a)$.
The product of these local factors is $W(n)/(n\tau(n))$, which is
strictly less than 2 at a solution: the other summand of the divisor
equation is $\sigma(n)>0$. Each $X_p(a)$ is at least 1 and increases
with $a$. Thus any divisor gives a lower bound on the product.

Set $Z=2^{k+1}$, $B=a+1$, $u=p-1$ and
$$R=(kZ+1)p(Bu-1),\qquad V=(k+1)ZBu^2.$$
The finite geometric-sum identities are
$W(2^k)=kZ+1$ and $u^2W(p^a)=p(Bu-1)p^a+1$. Dropping the final positive
unit gives $X_2(k)X_p(a)>2R/V$. Therefore $R<V$. If $s=k+1-p\ge0$,
this last inequality rearranges to
$$Bu(Zs+p)<p(kZ+1).$$
At $s=0$ it gives $a<2^p$. For $s>0$, dropping the term $Bup\ge p$
gives $Bus<pk$, or $as u<pu+s$. The exact first factor $X_p(1)$ gives
$k<2p$, so $s\le p$. If $s<p$, integrality gives $as\le p$. If $s=p$,
the same inequality gives $a=1$.

An additional prime divisor $q>p$ contributes at least
$X_q(1)=(2q+1)/(2q)$. Thus $R(2q+1)<2qV$. Also, for $h=2^kp^a$ and
the nontrivial complementary factor $m$, the divisor equation implies
$(2h\tau(h)-W(h))\tau(m)>\sigma(h)$. Since $\sigma(h)\ge(Z-1)p^a$,
the same two geometric sums yield
$$\tau(m)(V-R)>(Z-1)u^2.$$
On the diagonal $k=a=p$, $V=Z(p^2-1)^2$ and
$V-R=Z-p(p^2-2)\le Z-1$. At $p=k+1$ and $B=2^p$, instead
$V=p[2^p(p-1)]^2$ and $V-R=p$. Substitution gives the stated bounds.
These are necessary conditions; they do not assert the remaining inputs work.

## Lean replay

`dyadic-prime-staircase-245212.tar.gz` contains the 14 Lean source files
and replay helper, SHA-256
`dab9b8dc1e1ec1259930675bf502f3daff0b1fa410e599768a2ba23a6e478526`.
Extract the archive. From a built Formal Conjectures checkout at
`9097e2f90e66d2f6244209cb1c07f7120d17ec53` run:

```sh
lake env python3 /path/to/DyadicPrimeStairEdges245212/lean_source_bundle_245212.py --workers 2
```

In namespace `OMA.DyadicPrimeStair245212`, `.consequences` proves the
general exponent bounds, `.next_prime` and `.cofactor_count` give the two
gap inequalities, and `.diagonal`, `.diagonal_triple`, `.top_prime` and
`.top_count` prove the special cases. All audit to the three standard axioms.
