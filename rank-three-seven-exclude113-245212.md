# A245212: Lean excludes exponent 113 of seven

At dyadic order six, a number with exactly three distinct odd prime
divisors, least odd prime seven and $v_7(n)=113$ cannot satisfy the
original A245212 divisor equality. The two checked intervals for the
next prime meet at 6,281/6,282. The remaining odd prime and both remaining
exponents are unrestricted in the final statement.

The [complete seven-divisibility exclusion](seven-all-windows-245212.md)
uses Lean bounds and an exact GMP replay. This packet checks the whole
arithmetic argument for exponent 113 in Lean itself.

The [archive](rank-three-seven-exclude113-245212.tar.gz) contains all 569
Lean sources and replay instructions. SHA-256:
`71fcfd03521d3f54edf9a1516603aa214cd093e5a9d6ae2109ed55ed84b42520`.
`OMA.CountHybridA113.original` uses only `propext`,
`Classical.choice`, and `Quot.sound`.
