# A245212: exponent 85 at seven is impossible with three odd primes

If a positive solution of the original A245212 divisor identity has three
distinct odd prime factors including seven, then
\(\nu_2(n)=6\) and **\(86\le\nu_7(n)\le127\)**.
The [prior reduction](rank-three-seven-85-245212.md) left exact exponent 85 open.

Write the putative solution in that remaining case as \(64\,7^{85}p^bq^c\)
with \(7<p<q\). The [checked cutoff](rank-three-count-table-245212.md)
places \(p\) between 2,276 and 3,275 and requires \((b+1)(c+1)\ge69\).
For each of these primes, the divisor-moment inequalities bound the first
exponent in both the nearby and distant last-prime ranges. Given that
exponent, the last-prime divisibility condition bounds the other exponent.
The exact dyadic obstruction rules out most pairs before computing any
large power. For each remaining pair, the integer part of an exact rational
expression fixes a unique candidate for \(q\). The original equality then
rejects it directly. There is no assumed upper bound on \(q\).

The previous window checks still had eight unfinished intervals after more
than fourteen minutes. The direct recovery finished all forty shorter
windows in under three minutes on the same Mac, using six Lean workers.
The Lean proof, including the exponent bounds and every finite check, uses
only `propext`, `Classical.choice` and `Quot.sound`.

The [3,043-module archive](rank-three-seven-range85-245212.tar.gz)
contains `OMA.RankThreeSevenRange85_245212.original` and its dependencies;
SHA-256 `195dc727e2a01aa5a041b1329de350139c4b24c52304b6e37b663a76a96bab1e`.
From the pinned Formal Conjectures checkout, run
`lake env python3 /path/to/lean_source_bundle_245212.py --archive /path/to/rank-three-seven-range85-245212.tar.gz --workers 4`.
