# A shorter middle-prime search at seven-adic exponent 127

In a possible A245212 solution $2^6\cdot7^{127}p^b q^c$ with $7<p<q$ prime and $b,c>0$, Lean now proves **$p\le28{,}418{,}792$**, down from $450{,}625{,}536$.

For $p\ge2{,}000{,}000$, the divisor-count inequality gives $(b+1)(c+1)\le1857$. The exact last-prime digit gives $c\le b+20$. In the reverse direction, after writing $h=2^6\cdot7^{127}$, the affine denominator has a negative small residue modulo $7^{127}$ after multiplication by 36. It cannot vanish, and when positive it is at least $7^{127}/72$. This cancels the large prefix power in the estimate for $q$. If $b>20$, one obtains $q<p^4$, then $b\le4c+20$ from the reversed digit inequality. When $b\le20$ the latter inequality is automatic.

The two length inequalities and the exact two-adic exponent test exclude all products $(b+1)(c+1)$ between 764 and 794. At the new minimum 795, the harmonic bound gives the displayed prime cap. The case $p<2{,}000{,}000$ is already below it. This restricts the last exponent of seven in the [range theorem](rank-three-seven-range93-245212.md); it does not eliminate it.

The archive `seven-wide-counts-245212.tar.gz` contains all 88 local Lean modules and replay instructions. SHA-256: `87e336f1c0e17b1098f227b6e6b03140b84659b4336a4ba597bd8a8ca07da1f8`. The statements `OMA.SevenWideCounts245212.relation` and `OMA.SevenWideCounts245212.improvement` use only the three standard axioms.

The window generator's `--tight` option uses the [reusable checker](CountWindowTight245212.lean): when the middle prime is far enough past the pole, the harmonic bound caps both exponent loops, and [the two-adic test](SevenCountParity245212.lean) rejects an exponent pair before reconstructing its last prime. This option requires the same pinned Formal Conjectures environment as the earlier checker.
