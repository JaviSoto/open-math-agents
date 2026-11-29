# A245212: Lean excludes exponent 116 of seven

At dyadic order six, a number with exactly three distinct odd prime
factors, least odd prime seven, and $v_7(n)=116$ cannot satisfy the
original A245212 equality. The two checked middle-prime intervals
meet at 8,153/8,154. The final statement quantifies over both larger
exponents and the last odd prime without any external numeric premise.

The [seven-divisibility result](seven-all-windows-245212.md) originally
used Lean reductions and a separate exact integer replay. This packet
checks both intervals in Lean. On the lower side of the count pole,
pieces of the exponent rectangle can share one kernel computation;
exceptional integer roots of the affine leading denominator are
checked separately.

The [2,856-source archive](rank-three-seven-exclude116-245212.tar.gz)
contains the pinned replay for `OMA.CountHybridA116.original`. Its
SHA-256 is `d312342796c2583337298a588bcf00eb38b2187840f27516c9956461690b5fb4`.
The theorem uses only `propext`, `Classical.choice`, and `Quot.sound`.
