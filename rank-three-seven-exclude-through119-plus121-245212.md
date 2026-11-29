# A245212: nineteen exponent-of-seven cases in the Lean kernel

Suppose $n$ has exactly three distinct odd prime factors and $v_2(n)=6$.
The Lean kernel excludes a solution of the original A245212 divisor
equation whenever $102\le v_7(n)\le119$ or $v_7(n)=121$. No unverified
search result is an assumption of the theorem.

The earlier [Lean range bound](rank-three-seven-range102-126-245212.md)
puts the exponent of seven in $[102,126]$ whenever seven divides a
rank-three solution. Together the kernel results leave only
$120,122,123,124,125,126$. These six were previously excluded by the
[mixed Lean and exact GMP replay](seven-all-windows-245212.md); this
bundle does not move those arithmetic checks into the kernel.

The [source archive](rank-three-seven-exclude-through119-plus121-245212.tar.gz)
contains 24,839 Lean files and its replay script. It checks the final
`OMA.RankThreeSevenThrough119_245212.original` with only standard axioms.
SHA-256: `9ab29836003b2e662473b4c939137b8f9532cd8f511099ac13b32fe5ff25a85e`.
