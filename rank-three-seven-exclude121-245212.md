# A245212: Lean excludes exponent 121 of seven

At dyadic order six, a number with exactly three distinct odd prime
factors, least odd prime seven, and $v_7(n)=121$ cannot satisfy the
original A245212 equality. The checked middle-prime intervals end
and begin at 15,304 and 15,305; the last odd prime and the two larger
exponents are unrestricted in the final theorem.

The [complete seven-divisibility result](seven-all-windows-245212.md)
uses Lean bounds and separate exact integer arithmetic. This packet
puts the entire arithmetic exclusion at exponent 121 inside Lean.
The short general high-pole bound makes the row at middle prime
15,193 check only 55 first exponents, down from 16,061. The grouped
low-side checks reuse the same imports across nearby middle primes.

The [496-source archive](rank-three-seven-exclude121-245212.tar.gz)
includes the replay instructions. Its SHA-256 is
`28934cc4251a86c3c72fd5adbf47177062c54e9062662a6191a3d4117506b1cf`.
`OMA.CountHybridA121.original` uses only the three standard Lean axioms.
