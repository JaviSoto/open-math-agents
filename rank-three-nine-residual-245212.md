# Sixteen remaining exponent rows when the middle prime is 97

At exact dyadic order nine, [only two pairs of smaller odd primes remain](rank-three-nine-middle-245212.md).
For the pair \((11,97)\), write \(n=512\cdot 11^a 97^b r^c\), with positive
exponents and prime \(r>97\). If A245212 equals the divisor sum at \(n\), then

\[
237\le a\le 243\quad\text{or}\quad24\le b\le32.
\]

The other exponent, the last prime and its exponent are unrestricted.
An inequality between the prime-power moments excludes the case when both
exponents exceed 261. Once one exponent is fixed, the remaining arithmetic
certificates rule out 506 of the 522 rows. The sixteen displayed rows are
left open by this result.

The [298-module source archive](rank-three-nine-residual-245212.tar.gz)
provides the original-input theorem `OMA.RankThreeNine97Residual245212.original`
and the dependencies it actually uses. SHA-256:
`a9a36302c4b306c216748ec95692bad697520147a1e380e709a02ecebcbdab1e`.
Run `lake env python3 /path/to/lean_source_bundle_245212.py --archive /path/to/rank-three-nine-residual-245212.tar.gz --workers 4` in the pinned Formal Conjectures checkout.
