# No exponent-127 A245212 solution with middle prime at least two million

Suppose $2^6\cdot7^{127}p^b q^c$ solves A245212, with $7<p<q$ prime and positive exponents. Then **$p<2{,}000{,}000$**. This supersedes the [28,418,792 cap](seven-wide-counts-245212.md), and is more than 225 times smaller than the initial bound.

The earlier argument shows that if $p\ge2{,}000{,}000$ then $(b+1)(c+1)\le1857$, $c\le b+20$, and $q<p^4$ if $b>20$. The exact dyadic test and the lower divisor count 764 exclude every $b\le20$ under those inequalities. In particular both exponent lengths are at most 928.

Write $u=p-1$, $v=q-1$, $B=b+1$, $C=c+1$, and use $A,S,T$ for the fixed prefix's weighted sum, ordinary sum, and divisor-count mass. The rounded integer defect $E$ is the difference after the two finite geometric tails have been removed. Its scaled residue modulo $7^{127}$ is

$$36E\equiv-pq\bigl[769(Bu-1)(Cv-1)-762uv\bigr].$$

The residue on the right is negative, with magnitude at least $200pquv$ and less than $7^{127}$. The upper bound uses $q<p^4$ and the known bound on $BC$. Also $2AC\le Su$ and $2AB\le Sv$: both exponent lengths are at most 928. These last inequalities make the exact defect negative. Consequently $-36E\ge200pquv$. In the exact geometric-tail identity, if both $p^{b+1}$ and $q^{c+1}$ exceeded $S$, the corrections would give only $-36E\le72pquv$. Thus **one of $p^{b+1}$ and $q^{c+1}$ is at most $S$**.

The first option entails $b\le16$, already excluded. The second entails $c\le16$ and $q^c\le S$. The reversed last-prime digit then gives $b\le36$, and the product of lengths is at most $37\cdot17=629$, below the necessary 764. Both options are impossible.

The complete archive `seven-exponent127-sharp-245212.tar.gz` has 90 Lean modules and SHA-256 `e61d0d8f2b5ae8ccfdc3a597307b0120b8b86b4eb335bfcdcf2d1d1f8d4aaaae`. The reusable `OMA.SevenSmallPower245212.original` and the input theorem `OMA.SevenExponent127Sharp245212.original` were checked with only `propext`, `Classical.choice`, and `Quot.sound`. Replay from the pinned Formal Conjectures checkout with the script in the archive.
