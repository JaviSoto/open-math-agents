# A245212: order eleven with exactly three odd prime factors

No positive integer $n$ with $v_2(n)=11$ and exactly three distinct odd
prime factors satisfies the A245212 equality. Lean checks the result
from the original sequence and divisor-sum definitions; it requires
no external arithmetic certificate.

The result is `OMA.RankThreeDyadic11Complete245212.original`:

```lean
theorem original {n : ℕ} (pos : 0 < n) (order : n.factorization 2 = 11)
    (rank : (n.primeFactors.erase 2).card = 3) :
    OeisA245212.a n ≠ (σ 1 n : ℤ)
```

For least odd prime 3 or 5, or least prime 7 with exponent at least two,
multiplying the corresponding two prefix factors already exceeds the
allowed divisor balance. The remaining first power of seven is a
checked finite prime interval. The first prime 11 falls under the
earlier [least-eleven theorem at every order at least eleven](rank-three-least-eleven-entire-kernel-245212.md).

For the remaining prime bases, `RankThreeDyadic11Large245212`
uses the Euler inequality to enumerate all possible two-prime prefixes.
It separates the prefixes with a bounded third-prime interval from
the prefixes requiring a proof uniform in the final prime. The broad
middle-prime rows use two kinds of short arithmetic proof:

- The dyadic residue bound turns several long exponent intervals
  into much smaller rectangles. For example at the prefix containing
  $13^{86}$ and the moving middle prime 127, the first-exponent cap
  drops from 20,291 to 102.
- The grouped leading-digit check covers complete adjacent intervals
  when the residue bound does not apply. For the reversed row
  $37^{26}$ with 17, the Euler cutoff already reduces the first
  interval from 23,171 to 12,308.

Every row contributes an original-input exclusion theorem, and the
final vector proof joins their starting intervals. The numerical
constants proposed by the generators are checked by Lean.

To replay the [4,349 Lean sources](rank-three-order-eleven-complete-245212.tar.gz),
extract the archive and run its bundled script from a compiled
Formal Conjectures checkout at `9097e2f90e66d2f6244209cb1c07f7120d17ec53`:

```sh
lake env python3 /path/to/RankThreeDyadic11Complete245212/lean_source_bundle_245212.py --workers 4
```

The final axiom report uses only `propext`, `Classical.choice`, and
`Quot.sound`.
