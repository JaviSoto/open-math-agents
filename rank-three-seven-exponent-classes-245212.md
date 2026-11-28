# When 7 occurs an odd number of times

Suppose \(n=64\cdot7^a p^b q^c\) satisfies A245212's divisor equality,
where \(7<p<q\) are prime and \(a\) is odd. Then **at least one of the
other exponents is 6 modulo 8**. If either of them is odd, the other is
**30 modulo 32**. These restrictions hold however large the exponents and
primes are.

More precisely, \(32\mid (b+2)(c+2)\); if both exponents are even,
\(64\nmid (b+2)(c+2)\). For example, an even-even pair has one
exponent divisible by 4 and its partner 14 modulo 32, or one exponent
2 modulo 8 and its partner 6 modulo 16. Either ordering is possible under
this necessary test.

Apply [the exact two-adic order comparison](exponent-parity-245212.md)
with three odd primes and exact dyadic order 6. Write \(v\) for the number
of factors of two. Since \(a\) is odd, \(v(a+2)=0\); the prime 7
alone contributes \(v(7+1)-1=2\) to the ordinary-divisor surplus \(U\).
The comparison threshold is 7. Hence \(v(b+2)+v(c+2)\ge3+2=5\).
If \(b,c\) are both even, \(U=2\) and this is equality. If \(b\) is
odd, \(v(b+2)=0\), forcing \(32\mid c+2\); interchange \(b,c\) for
the converse orientation.

The [Lean proof](SevenExponentProduct245212.lean) starts at the divisor
identity. The [complete 10-module archive](rank-three-seven-exponent-classes-245212.tar.gz)
replays in the pinned Formal Conjectures checkout using
`lake env python3 /path/to/lean_source_bundle_245212.py --archive /path/to/rank-three-seven-exponent-classes-245212.tar.gz --workers 3`.
